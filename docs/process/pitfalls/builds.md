# Pitfalls: Builds and make verify

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `scripts/verify.py` exits 124, or `dune build` times out with no new `.vo` for a long
  time, after a change to a widely imported file, even a comment edit (`Reals/`,
  `Hierarchy/`, `Categories/BinProduct`, `Topology/Base`, `Topology/Metric`: 735
  dependents): the rebuild of most of the library is only slow, over 30 minutes in the
  worst case, and dune keeps what it built. A second 124 is not yet a hang. Run `timeout
  560 opam exec --switch=. -- dune build -j8` as its own command until it exits 0, then
  `verify.py`, which then has little to rebuild. If no `.vo` appears, `ps` may show a
  `rocqworker ... -l AssumptionsN.v` child of this session's dune: the theories are built
  and the assumption audit is running, so run `verify.py`, which finishes it (about 530 s)
  (2026-11-14).
- `verify.py` times out twice with the last log line `rocq audit/Assumptions.out`: the
  audit is one action and restarts after a timeout. Time one shard alone; if it finishes,
  run `timeout 1800 opam exec --switch=. -- dune build -j1 audit/Assumptions.out` in the
  background with the Bash tool's own `timeout` at 1900000 too (its background default of
  10 minutes stops it otherwise, whatever `timeout(1)` says), wait for its notice, then
  run `verify.py` (11 min 38 s, then 16 s; about 25 minutes after an edit to a base
  file). Make every edit under `theories/` before that build: any later one, even a
  dropped import in a leaf file, reruns the whole audit (2026-11-15).
- `_build/default/audit/Assumptions.out` with an old mtime after a change: dune's shared
  cache hard-links an identical output. Ask `dune build -j1 audit/Assumptions.out`, not the
  mtime; a `make verify` of about 10 s after a full build has run the audit (2026-10-30).
- "Command got signal KILL" on `theories/dune` (or `audit/dune`) has three causes.
  - From `dune build theories/<Dir>/<File>.vo` on a new file whose dependencies are built:
    a hang in that file, stopped by the memory cap. Do not rerun it; compile truncated
    copies under `systemd-run ... MemoryMax=2G` to find the sentence, or step to it with
    `rocq_start` from a preamble. The cause is usually a search that does not end (see
    "Instance search: searches that do not end") (2026-11-07).
  - In a capped session, with the rocq server's `pet` grown (2 GB after a few `rocq_start`s):
    it counts against the cap. Stop this session's `pet` by its PID before `make verify`;
    the server starts a new one. If an audit part grows past the cap, raise `SHARDS` in
    `scripts/check_assumptions.py` and name the new files in `audit/dune` (2026-10-30).
  - From `verify.py` or `dune build -j3` to `-j8` in a session capped at 6 GB, while many
    targets rebuild at once (after edits to several files with many dependents):
    `memory.events` under the session's cgroup shows `oom_kill`. Since 2026-11-16 `make
    build`, and so `verify.py`, runs `-j3` by itself when `-j8` fails; if `-j3` is killed
    too, run `timeout 570 opam exec --switch=. -- dune build -j2` until it exits 0, then
    `verify.py`; `--display short` shows which target is left. On 2026-11-16 two rebuilds
    of most of the library (the ring tactics moved to `Hierarchy/`, then `Reals/` migrated
    to them) lost jobs of 1.3 to 2.8 GB at `-j8` and again at the `-j3` fallback, beside
    another repository's `-j8`; `-j2 @@theories/default` then finished each in minutes. `Complexity/AkraBazziCorrection` alone peaks near 3 GB
    and is killed beside other compiles even at `-j3`: find the unbuilt target (the `.v`
    with no `.vo` under `_build/default`) and build it alone with `-j1`, 85 to 92 s
    (2026-11-13).
- "Another Dune instance is currently running": an outer `timeout` around
  `scripts/verify.py`, shorter than its own bound, killed the script but left its `make
  verify` and `dune build` running. Stop only those two PIDs, then run the script alone,
  without an outer `timeout`, with the Bash tool's timeout at 10 minutes (2026-11-08).
- A build that prints nothing: `timeout 170 ... dune build ... > log 2>&1` is silent on
  success and on a hang. Print the status with `; echo "exit $?"` (2026-11-05).
- A wait loop `until ! pgrep -f '<pattern>'; do sleep 5; done` never ends: the loop's own
  command line contains the pattern, so `pgrep -f` always finds it. Wait on the background
  task's own notice, or on the PID it printed (`kill -0 <pid>`), and stop such a loop by
  its task ID (2026-11-14).
- `Error: Unknown option -arg` from `rocq compile` on a scratch file: `_CoqProject`'s `-arg`
  lines are not `rocq compile` options. Pass `-R <repository>/_build/default/theories Quince
  -noinit -indices-matter`, without `-arg` (2026-11-06).
- Testing which imports a file needs, by removing each from a scratch copy compiled against
  the built tree:
  - Check the script first: the unedited copy must compile and removing `Basics` must
    fail. Otherwise every result means nothing:
    - the copy still compiles but proves nothing: a pattern that forbids a `.` after the
      module name skips the last name before the command's final `.`. Allow a `.` not
      followed by a letter, and drop a `From … Require Import .` line left empty, which is
      otherwise a syntax error (2026-11-13);
    - every compile fails with "makes inconsistent assumptions", even with nothing
      removed: `dune build` of only the edited file left the files between it and the
      next one built against its old `.vo`. Before testing a file, `dune build` that file
      itself, which rebuilds what it loads; a script that only builds each file it edits
      leaves the unedited files between them stale (2026-11-17).
  - A pattern for one-line `From … Require Import … .` commands skips a command continued
    on the next line; test those names by hand (2026-11-15).
  - It is slow. Skip the test for a `Quince` module the file's built
    `_build/default/theories/<path>.glob` references (an `R<start>:<end> <module> ` line
    that is not a `lib` line) outside the import statements, since a short name resolves
    only through an import; compile-test the rest, the `HoTT` facades, and every import of
    a file that imports a `Require Export` facade. Testing alone, with no edit between
    tests, is quick (427 imports in 192 files in 3 minutes). Pruning one file at a time,
    with a `dune build` of each before and after its test, costs about 30 s per file in
    dune's start-up. A file slow to compile pays it once per import: test each import
    alone for 60 s, where an error means it is needed, then remove the rest together in
    one full compile. Where no file of the directory re-exports, skip the per-file `dune
    build`: test every file against the unedited built tree, then each file's passing
    removals together (adding them back one at a time if that fails), write all the
    edits, and build once, restoring an import where a file further up breaks (424
    removals in 180 files in about 15 minutes). The rebuild of the files above a pruned
    directory then needs the first entry above (2026-11-14).
  - Writing removals back joins lines: deleting a name with the whitespace before it takes
    the newline when the name ends a line. Delete it with the spaces on its own line, and
    drop a line left empty (2026-11-14).
