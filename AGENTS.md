# AGENTS.md

Guidance for coding agents working in Quince. `CLAUDE.md` is a symlink to
this file.

## What this is

A library of mathematics in homotopy type theory in Rocq, written by
coding-agent sessions from the mathematical literature. The library is
`theories/` (namespace `Quince`). `docs/standards/` says what a file must
satisfy, `docs/process/` how work is chosen, reviewed and recorded, and
`docs/sources/` which work each file follows.

## Read in this order

1. `GOAL.md`: the cycle (plan, build, land) and the batch in progress.
2. `docs/process/entry/README.md`: the steps every batch shares. Its
   first step selects the work, and the kind of work names one entry
   document.
3. That entry document, and what it lists. Read no other process or
   standards file at the start.

Search, do not read: `docs/process/pitfalls/` by the error text when a
step fails, and `docs/process/backlog.md` for the row or file in hand.
`docs/process/decisions.md` holds only arriving owner decisions not yet
folded; once folded, their rules live in the rule files and
`git log -p -- docs/process/decisions.md` keeps the full relayed text,
so a batch does not need it.
`docs/vision.md` and `docs/literature.md` are for planning a new
subject.

## When rules pull apart

Each line restates a rule that its file or the standards state in
full. Earlier lines win (owner, 2026-11-20).

1. **`main` stays clean, verified and pushed.** A batch that cannot
   finish takes the goal's partial-batch exit, because the next session
   starts from the repository alone.
2. **The library claims only what it proves.** No unmarked `Admitted`,
   no axiom, a hypothesis bound where it is used, a citation that says
   what the source says. Landing less is better than overstating.
3. **An owner decision, as the rule file states it.** Where a decision
   and the repository disagree, do the part that is clear, say the
   conflict in the commit message, and put the question under
   "Questions for the owner" in the backlog. For any question that a
   rule here sends to the owner, a session may follow the steps
   in Feijoa's
   [Settling a question without the owner](https://github.com/d2b4/feijoa/blob/main/docs/organization.md#settling-a-question-without-the-owner)
   instead of asking (owner, 2026-12-26). Items 2 to 6 of
   [the list above them](https://github.com/d2b4/feijoa/blob/main/docs/organization.md#what-stays-with-the-owner)
   always stay with the owner here too, and so does what this
   repository is for.
4. **A script-checked standard before a guideline.** The guidelines
   (about fifteen tactics a proof, about 250 lines a file) are for
   reviews to raise. No script enforces them, and code is never
   compressed to meet one.
5. **The selection order decides what comes next.** A handoff, a hint
   or a backlog line is advice.
6. **Between two ways that satisfy the rules, take the one that needs
   no upkeep:** a fact stated once, a list a script derives, a change a
   script can undo.

When a rule or a request can be met in two ways that change different
numbers of files, take the smaller, and ask before the larger
(`docs/process/entry/mechanical-change.md`, "Guard rails").

## Rules that apply everywhere

- **No Stdlib.** The library is built with `-noinit`, so Stdlib's `eq`,
  `nat` and `list` clash with Coq-HoTT's. For ring and field identities
  use `cring_paths` and `cfield_paths`.
- **No `Admitted` on `main` without the `TODO: stuck` marker, and no
  `Axiom`.** `make verify` fails on either, and on a `Theorem` that
  rests on an axiom outside `audit/allowed-axioms.txt`.
- **Every new `.v` file has its header and its ledger row**
  (`docs/standards/file-layout.md`). A new source passes the license
  gate in `docs/standards/licensing.md` before its first file is
  written, so that a disallowed source never enters the tree.
- **No `.vo` beside a source:** dune refuses to build while one is
  there. Never run `rocq compile` on a file inside `theories/`; compile
  scratch or truncated copies in a temporary directory outside the
  repository, with the flags in `_CoqProject`.
- **Do not edit `_opam/`, `_build/` or the lock file by hand.** Change
  `quince.opam`, then run `make setup` and `make lock`.

## Commands

- Build: `make`. If `rocq` is missing, run `make setup` first.
- Build one file:
  `opam exec --switch=. -- dune build theories/<path>.vo`.
- Verify before landing: `python3 scripts/verify.py`, in the
  foreground. It runs `make verify` (toolchain pins, build, the
  scripts' tests, `scripts/check_standards.py`, and the assumption
  audit `scripts/check_assumptions.py`) under a timeout and prints only
  what failed. Exit status 124 is a timeout: run it once more, since
  dune keeps what it built.
- Find a lemma by its type, or read a statement or a module's API: the
  `rocq-search` skill (`.claude/skills/rocq-search/SKILL.md`), before
  reading `theories/` with grep, sed or cat.
- Step through a proof with coq-lsp (in `./_opam`) or an MCP client
  over it, in preference to editing and recompiling. It reads
  `_CoqProject` from the repository root, which maps `Quince` to
  `_build/default/theories`, so run `make` first.
