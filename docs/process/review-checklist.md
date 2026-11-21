# Review checklist

Before a commit to `main`. Each line names the rule it checks; the rule
and its reason are in the file named.

- `python3 scripts/verify.py` exits 0 (toolchain pins, full build,
  standards script, assumption audit).
- Each new or changed `.v` file's header names its source and layer,
  matches its ledger row, and states facts about its own file only; a
  changed file loses any reference to other files or hand-kept count it
  had ([file-layout.md](../standards/file-layout.md)).
- Every numbered result a header, docstring or ledger row cites (a
  theorem, lemma, proposition, equation or page) is stated as the source
  states it, or the citation names each difference: a hypothesis added or
  a proof step assumed, a weaker conclusion, a special case, or one step
  of the cited proof. Check it in the source, read for this commit, not
  recalled; "following Theorem X" for a file that proves part of Theorem
  X is an overstatement.
- Where the source has a side condition, the statement has it too, or the
  header says that a total operation's value off its domain is meant
  ([proofs.md](../standards/proofs.md), "Total operations keep their
  values off the domain").
- No `Admitted` without the `TODO: stuck` marker, and every marked stub
  has a backlog entry ([proofs.md](../standards/proofs.md)).
- No new `Axiom`, and no change to `audit/allowed-axioms.txt` without
  the owner's decision and the reason in the commit message.
- The main theorem is a `Theorem`, `Corollary` or `Proposition`, so
  the assumption audit covers it,
  and each declaration binds `ExcludedMiddle` and `Univalence` only
  where it uses them ([proofs.md](../standards/proofs.md), "What a
  theorem may assume").
- No new file defines a structure `theories/` already has, every new
  structure is an `IsX` class over an explicit carrier
  ([hierarchy.md](../standards/hierarchy.md)), and no import names a
  declaration above the kernel line
  ([kernel.md](../standards/kernel.md)).
- No new lemma restates, under another name, one that the file's
  imports or a lower file already state: each helper's statement was
  searched for with `Search` before it was written
  ([naming.md](../standards/naming.md), "One name, one statement";
  [porting-workflow.md](porting-workflow.md), step 6).
- Each new or changed `.v` file imports what it uses and nothing else
  ([imports-and-layers.md](../standards/imports-and-layers.md)).
- No new instance is an orphan: each lives in the file of its class or
  of its type ([hierarchy.md](../standards/hierarchy.md), "No orphan
  instances").
- The commit touches the `.v` file, its ledger row, and the concept
  map row whose state it changes, together.
- A `Review:` commit changes no `.v` file except to delete a stale
  derivable reference from a comment in a file that is not widely
  imported, and each finding in its message has an entry under "Known
  defects" in the concept map ([reviewing.md](reviewing.md)).
- A commit that fixes a finding removes its "Known defects" entry and
  names in its message the statements that changed.
- No standing document gained history: what the batch did is in the
  commit message, and the map, the plans and the rule files say only
  what holds now and what is left ([README.md](README.md)).

If a reviewer cannot run the build, the reviewer asks for the
`make verify` output in the handoff and does not rely on a summary.
