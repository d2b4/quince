# Pitfalls: Builds and make verify

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `scripts/verify.py` exits 124 ("timed out after 570s", last line `make: *** [Makefile:26:
  build] Terminated`), or `dune build` makes no new `.vo` for a long time, after a change
  to a widely imported file, even a comment edit (`Numbers/Cuts`, `Reals/`, `Hierarchy/`,
  `Topology/Base`): the rebuild of most of the library is only slow, and dune keeps what it
  built. Run `verify.py` once more; a second 124 is not yet a hang. If it repeats, run
  `timeout 560 opam exec --switch=. -- dune build -j8` as its own command until it exits 0,
  then `verify.py`. If no `.vo` appears, `ps` may show a `rocqworker ... -l AssumptionsD.v`
  child of this session's dune: the theories are built and the audit is running, so run
  `verify.py`, which finishes it. A change under `Numbers/` cost one 124 and then 7 minutes
  (2026-11-19).
- Before 2026-11-20 the audit was one action, restarted whole after a timeout, and a plain
  `dune build` ran it too, since the root had no `dune` file and its default alias was
  every target. Now each top-level directory of `theories/` is a shard with its own rule
  (`audit/dune`), a plain build skips them, and a timeout keeps the shards that finished:
  `verify.py` once more finishes the rest. One shard alone is
  `opam exec --switch=. -- dune build -j1 audit/AssumptionsD.out`; the 28 took 230 s in
  all, TypeTheory the longest at 52 s (2026-11-20).
- `_build/default/audit/AssumptionsD.out` with an old mtime after a change: dune's shared
  cache hard-links an identical output. Ask `dune build -j1 audit/AssumptionsD.out`, not
  the mtime (2026-10-30).
- "Command got signal KILL" on `theories/dune` (or `audit/dune`) has three causes.
  - From `dune build theories/<Dir>/<File>.vo` on a new file whose dependencies are built:
    a hang in that file, stopped by the memory cap. Do not rerun it; compile truncated
    copies under `systemd-run ... MemoryMax=2G` to find the sentence, or step to it with
    `rocq_start` from a preamble. The cause is usually a search that does not end (see
    "Instance search: searches that do not end") (2026-11-07).
  - In a capped session, with the rocq server's `pet` grown (2 GB after a few `rocq_start`s):
    it counts against the cap. Stop this session's `pet` by its PID before `make verify`;
    the server starts a new one. If one audit shard grows past the cap, split its
    directory's key in `shards` of `scripts/check_assumptions.py` (2026-10-30; the largest
    shard took 1.4 GB on 2026-11-20).
  - From `verify.py` or `dune build -j3` to `-j8` while many targets rebuild at once, beside
    another repository's build: `memory.events` under the session's cgroup shows
    `oom_kill`. `make build`, and so `verify.py`, falls back to `-j3` by itself; if that is
    killed too, run `timeout 570 opam exec --switch=. -- dune build -j2 @@theories/default`
    until it exits 0, then `verify.py`; `--display short` shows which target is left.
    `Complexity/AkraBazziCorrection` alone peaks near 3 GB: find the unbuilt target (the
    `.v` with no `.vo` under `_build/default`) and build it alone with `-j1` (2026-11-16).
- "Another Dune instance is currently running": an outer `timeout` around
  `scripts/verify.py`, shorter than its own bound, killed the script but left its `make
  verify` and `dune build` running. Stop only those two PIDs, then run the script alone,
  without an outer `timeout` shorter than its own, with the Bash tool's timeout at 10
  minutes (2026-11-08).
- A build that prints nothing: `timeout 170 ... dune build ... > log 2>&1` is silent on
  success and on a hang. Print the status with `; echo "exit $?"` (2026-11-05).
- A wait loop `until ! pgrep -f '<pattern>'; do sleep 5; done` never ends: the loop's own
  command line contains the pattern, so `pgrep -f` always finds it. Wait on the background
  task's own notice, or on the PID it printed (`kill -0 <pid>`), and stop such a loop by
  its task ID (2026-11-14).
- `Error: Unknown option -arg` from `rocq compile` on a scratch file: `_CoqProject`'s `-arg`
  lines are not `rocq compile` options. Pass `-R <repository>/_build/default/theories Quince
  -noinit -indices-matter`, without `-arg` (2026-11-06).
- Testing whether a file uses an import. Since item 8 of the decisions of 2026-11-18
  (late), an import goes only when nothing in the file uses it, so compiling without it
  is a first filter, not the test.
  - A `Quince` module the file's built `_build/default/theories/<path>.glob` references
    (an `R<start>:<end> <module> ` line that is not a `lib` line) outside the import
    statements is used: a short name resolves only through an import. An instance, a
    notation or a tactic leaves no such line, so for a module that passes this test,
    compile a scratch copy without it and compare the statements' printed form too
    (2026-11-14).
  - A script that removes imports from scratch copies: check it first. The unedited copy
    must compile and removing `Basics` must fail. A pattern that forbids a `.` after the
    module name skips the last name before the command's final `.`; a `From … Require
    Import .` line left empty is a syntax error; a pattern for one-line commands skips a
    command continued on the next line (2026-11-15).
  - Every compile fails with "makes inconsistent assumptions", even with nothing removed:
    `dune build` of only an edited file left the files between it and the next one built
    against its old `.vo`. Before testing a file, `dune build` that file itself
    (2026-11-17).
  - Writing a removal back: deleting a name with the whitespace before it takes the newline
    when the name ends a line. Delete it with the spaces on its own line, and drop a line
    left empty (2026-11-14).
- A grep for the files that import a module, `git grep 'Require.*\bName\b'`, misses every
  `From … Require Import` continued onto a second line, so a file shown as without
  importers may have some (`Measure/SigmaFiniteCover` imports `HahnKolmogorovUnique`, and
  `Measure/Fubini` imports `IteratedIntegrable`, on their second lines). List them with
  `git grep -lw Name -- 'theories/*.v'` and read each hit; a scratch compile reporting
  "makes inconsistent assumptions over library" names one missed (2026-11-19).
- A `.vo` older than its source does not mean the file failed to build: dune
  keys its cache on content, so a source put back to a version it already
  built gets no new `.vo`, and a timestamp check lists it as unbuilt. Ask
  dune instead: build the files alone and read the errors, and send
  dune's errors to a log with `> LOG 2>&1` (not `2>&1 > LOG`, which
  leaves them on the terminal) (2026-11-19).
- In the classical-block rewrite, an error inside an inner `Context` is
  printed as `UNDEFINED EVARS` or "Could not find an instance … ?lem"
  at the whole `Context` command, not at the binder; under
  `hierarchy_scope` almost any binder over `R` needs `lem` and `ua`
  (`0`, minus, `Rabs`, the order go through `R_structure`).
  Bind the hypotheses the message names at the start of that
  section's `Context` (2026-11-19).
- A commit message written with `cat > msg <<EOF` loses every backticked
  span (`{lem: command not found`), since an unquoted heredoc runs
  command substitution; the commit is already made, and a pushed one
  cannot be amended. Quote the delimiter (`<<'EOF'`) and add the plan
  with a second command, or write the message with Python (2026-11-19).
- A build killed ("Command got signal KILL") at a `cbn in h |- *` on a
  ball in a normed space's metric, `preimage u (ball (norm_dist nrm) x e)
  k`: `cbn` unfolds the norm's real arithmetic without end. `change` the
  hypothesis and the goal to the inequality `nrm (x - u k) < e` instead
  (`Functional/NormEquivRn`, 2026-11-20).
- A build killed ("Command got signal KILL") at `exact (normed_nonneg _)`
  for a goal `0 ≤ basis_norm c`, a norm defined as `nE (f c)`: the
  unifier unfolds the real arithmetic looking for the norm. Name it:
  `normed_nonneg (nrm := nE) (f c)` (`Functional/NormFinBasis`,
  2026-11-20).
- "Could not find an instance for the following existential variables:
  ?H : Plus R ... ?IsAbsValue0 : IsAbsValue Rabs" at `is_lim_metric_iff
  (norm_dist nE) (IsMetric0 := ismetric_norm_dist Rabs nE)`: the file
  does not import `Functional/NormedInstances` (for `IsAbsValue Rabs`)
  or `Reals/Structure` (for `R_ring`). The error lists every instance,
  not only the missing ones (`Functional/NormFinBasis`, 2026-11-20).
