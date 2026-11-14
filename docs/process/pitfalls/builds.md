# Pitfalls: Builds and make verify

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- A comment edit still rebuilds every dependent: after touching a widely imported file such as
  `Optimization/GradientDescent`, `dune build` took over 570 s and `verify.py` another 504 s. Run
  them as two separate commands, each within the 600 s tool limit (2026-11-08).
- `Error: Unknown option -arg` from `rocq compile` on a scratch file: `_CoqProject`'s `-arg`
  lines are not `rocq compile` options. Pass `-R <repository>/_build/default/theories Quince
  -noinit -indices-matter`, without `-arg` (2026-11-06).
- A build that prints nothing: `timeout 170 ... dune build ... > log 2>&1` is silent on
  success and on a hang. Print the status with `; echo "exit $?"` (2026-11-05).
- "Command got signal KILL" on `theories/dune` (or `audit/dune`) has four causes.
  - From `dune build theories/<Dir>/<File>.vo` on a new file whose dependencies are built:
    a hang in that file, stopped by the memory cap. Do not rerun it; compile truncated
    copies under `systemd-run ... MemoryMax=2G` to find the sentence, or step to it with
    `rocq_start` from a preamble. The cause is usually a search that does not end (see
    "Instance search: searches that do not end") (2026-11-07).
  - From `scripts/verify.py`, with exit 124 twice and no compile error, after a change to
    a low file (`Reals/`, `Hierarchy/`, `Categories/BinProduct`, `Topology/Base`): the
    rebuild of most of the library is only slow, over 25 minutes in the worst case, and dune
    keeps what it built. Before calling a second timeout a hang, run `timeout 540 opam exec
    --switch=. -- dune build -j8` until it prints nothing, then `verify.py` (2026-11-06).
  - In a capped session, with the rocq server's `pet` grown (2 GB after a few `rocq_start`s
    on `MDP` files): it counts against the cap. Stop this session's `pet` by its PID before
    `make verify`; the server starts a new one. If an audit part grows past the cap, raise
    `SHARDS` in `scripts/check_assumptions.py` and name the new files in `audit/dune`
    (2026-10-30).
  - From `scripts/verify.py` in a session capped at 6 GB, after edits to the comments of
    several files with many dependents: eight workers rebuild those dependents at once, and
    `memory.events` under the session's cgroup shows `oom_kill`. Run `timeout 570 opam exec
    --switch=. -- dune build -j3` until it exits 0, then `verify.py`, which then has
    nothing to rebuild. After comment edits to `Hierarchy/Ring` and five other
    `Hierarchy/` files it took five runs, the last two on the `audit/Assumptions.out`
    shards; `--display short` shows which target is left (2026-11-11).
  - From `dune build -j3` to `-j8` (or `verify.py`) after a change under `Combinatorics/`
    or `Reals/`, with every other target built: `Complexity/AkraBazziCorrection` alone
    peaks near 3 GB, and is killed beside other compiles. Find the unbuilt target (the `.v`
    with no `.vo` under `_build/default`) and build it alone with `-j1`: 85 to 92 s
    (2026-11-13). Also after a change to `Hierarchy/DecidablePseudoOrder`, in a 6 GB
    session, where `-j3` was killed as well (2026-11-13, batch 217).
- "Another Dune instance is currently running", after `timeout` around `scripts/verify.py`,
  which killed the script and left its dune running. The script bounds itself: stop that
  dune by its PID, then run it alone with the Bash tool's timeout at 10 minutes
  (2026-11-05).
- `_build/default/audit/Assumptions.out` with an old mtime after a change: dune's shared
  cache hard-links an identical output. Ask `dune build -j1 audit/Assumptions.out`, not the
  mtime; a `make verify` of about 10 s after a full build has run the audit (2026-10-30).
- An outer `timeout` shorter than `scripts/verify.py`'s own bound kills the script but leaves its `make verify` and `dune build` running, and the next run stops with "Another Dune instance is currently running": a full rebuild after a comment edit takes about 520 s, so give it `timeout 590`, and if one was orphaned stop only those two PIDs (2026-11-08).
- Testing imports by deleting a module name from a scratch copy, the copy still compiles but proves nothing: a pattern that forbids a `.` after the name skips the last name before the command's final `.`. Allow a `.` not followed by a letter, and drop a `From … Require Import .` line left empty, which is otherwise a syntax error. Check the script first by removing `Basics`, which must fail (2026-11-12).
- Testing imports file by file up a chain, every scratch compile of a later file fails, even with nothing removed: `dune build` of only the edited file left the files between it and the next one (`Representativeness` between `SymmetrisationBlock` and `RepresentativenessGhost`) built against its old `.vo`, so loading both fails with "makes inconsistent assumptions". Before testing a file, `dune build` that file itself, which rebuilds what it loads, and check that the unedited copy compiles (2026-11-13).
- A wait loop `until ! pgrep -f '<script>'` never ends: `pgrep -f` matches the loop's own command line, which contains the pattern. Wait on the background task's own notice, or match a PID file, and stop such a loop by its task ID (2026-11-12).
- After an edit with many dependents (`Topology/Metric`: 735 files), `dune build -j3` under `timeout 570` can time out several times with no new `.vo` for half an hour and look hung. It is in the assumption audit: `ps` shows a `rocqworker ... -l AssumptionsN.v` child of this session's dune. The theories are built; run `scripts/verify.py`, which finished it in 534 s (2026-11-13).
- Testing every import of all 296 `TypeTheory/` files by a scratch compile of each removal went at 73 files in 30 minutes, since a slow file (`KanCoe`, 230 s) pays its compile time once per import. Skip the test for a `Quince` module the file's built `_build/default/theories/<path>.glob` references (an `R<start>:<end> <module> ` line) outside the import statements' byte ranges, since a short name resolves only through an import; compile-test the rest, the `HoTT` facades, and every import of a file that imports a `Require Export` facade. The other 223 files then took about an hour. A file whose own compile passes `timeout 120` (`GlueIcomProblem`, `IntervalGlue`, `UaLine`) needs a longer bound: test each import alone for 60 s, where an error means it is needed, then remove the rest together in one full compile (2026-11-13).
- Pruning the imports of all 198 `Categories/` files took about two hours although each scratch compile took under a second: the `dune build` of each file before and after its test (about 30 s each, mostly dune's start-up) was nearly all of it. The rebuild of the 500 `TypeTheory/` and `Logic/` files above them then outran `scripts/verify.py`'s 570 s twice; `timeout 560 dune build -j8` once more finished it, and verify then passed in 12 s (2026-11-14).
