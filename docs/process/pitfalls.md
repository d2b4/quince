# Pitfalls

Traps met while proving, grouped by tool, one file per tool under
[pitfalls/](pitfalls/). Each entry is one trap. It starts with what a
session would search for, the tactic or command and the exact error
text; then the fix; then one date, the last time the trap was met. A
file is named only when the fix depends on it. The backlog keeps work,
blocked items and decisions; a pitfall goes here (owner decision,
2026-10-21). Remove an entry when the tool is fixed so that the trap is
gone.

**Do not read them at the start.** When a step fails, search by the
error text or the tactic: `grep -rn '<error words>' docs/process/pitfalls/`.
Hints and the backlog cite a section by its heading, as
"(`pitfalls.md`, Universes)"; the table below gives its file.

**Search before adding.** Before writing an entry, search the files for
the tactic and for the error message. If an entry matches, extend it
and update its date instead of adding another; otherwise add it to the
file of its tool. Each review consolidates one section by these rules
([reviewing.md](reviewing.md)). A new tool gets a new file and a row
here; `git add` it before `make verify`.

The sections were one file until 2026-11-11, when it had 1,231 lines
(restructuring of 2026-11-07, part 2); `git show 1d996b83:docs/process/pitfalls.md`
has its last version.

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
