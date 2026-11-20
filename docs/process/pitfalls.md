# Pitfalls

Traps met while proving, grouped by tool, one file per tool under
[pitfalls/](pitfalls/). Each entry is one trap. It starts with what a
session would search for, the tactic or command and the exact error
text; then the fix; then one date, the last time the trap was met. A
file is named only when the fix depends on it.

**Do not read them at the start.** When a step fails, search by the
error text or the tactic: `grep -rn '<error words>' docs/process/pitfalls/`.
Hints and the backlog cite a section by its heading, as
"(`pitfalls.md`, Universes)"; the table below gives its file.

**Search before adding.** Before writing an entry, search the files for
the tactic and for the error message. If an entry matches, extend it
and update its date; do not add another. Otherwise add it to the file
of its tool. A new tool gets a new file and a row here; `git add` it
before `make verify`.

**What does not belong here.** Open work, a blocked row or a tool
defect goes to the [backlog](backlog.md), and a pitfall never goes
there (owner, 2026-10-21): a pitfall does not land, so it would never
leave. A trap that holds for the
whole library, whatever the tool, is a rule: put it in the standard
where it applies, with its reason, so that it is read before the
mistake and not searched for after it.

**Entries leave.** Remove an entry when the tool is fixed so that the
trap is gone, or when a standard or a script check now prevents it.
Each review consolidates one file by the rules in
[reviewing.md](reviewing.md), "Consolidating pitfalls".

| Section | File |
| --- | --- |
| linarith | [linarith.md](pitfalls/linarith.md) |
| ring_paths and field_paths | [ring-paths.md](pitfalls/ring-paths.md) |
| Notations | [notations.md](pitfalls/notations.md) |
| Universes: diagnosis and sections | [universes-diagnosis.md](pitfalls/universes-diagnosis.md) |
| Universes: measures and σ-algebras | [universes-measures.md](pitfalls/universes-measures.md) |
| Instance search: missing or wrong instances | [instances-missing.md](pitfalls/instances-missing.md) |
| Instance search: missing or wrong instances, on the cuts | [instances-cuts.md](pitfalls/instances-cuts.md) |
| Instance search: searches that do not end | [instances-looping.md](pitfalls/instances-looping.md) |
| Wild categories | [wild-categories.md](pitfalls/wild-categories.md) |
| rocq-mcp | [rocq-mcp.md](pitfalls/rocq-mcp.md) |
| Builds and make verify | [builds.md](pitfalls/builds.md) |
| Other tactics: truncations, destruct and induction | [tactics-truncations.md](pitfalls/tactics-truncations.md) |
| Other tactics: cbn, rewrite, change and apply | [tactics-rewriting.md](pitfalls/tactics-rewriting.md) |
| Other tactics: arguments, names and unification | [tactics-unification.md](pitfalls/tactics-unification.md) |
| Other tactics: partial setoids and hyperdoctrines | [tactics-setoids.md](pitfalls/tactics-setoids.md) |
| Other tactics: cubes, presheaves and Kan fibrations | [tactics-cubes.md](pitfalls/tactics-cubes.md) |
| check_standards | [check-standards.md](pitfalls/check-standards.md) |
| New files | [new-files.md](pitfalls/new-files.md) |
