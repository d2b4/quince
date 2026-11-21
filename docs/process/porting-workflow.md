# Porting workflow

For one file from an already-selected source.

1. **Read the statement upstream.** Identify the mathematical content,
   the hypotheses, and the proof's main steps. Note which tactics or
   library facts it uses. For a row that links a hint in `docs/hints/`,
   read the hint first, and update it in the same commit if the batch
   departs from it.

2. **Write the header first.** Create `theories/<Subject>/<Name>.v`
   starting with the docstring of
   [file-layout.md](../standards/file-layout.md). dune picks the file
   up; no list names it. Below the header come its imports, one module
   per line ([imports-and-layers.md](../standards/imports-and-layers.md)),
   and any instance the file declares is `#[export]` and lives with its
   class or its type ([hierarchy.md](../standards/hierarchy.md),
   "Instances are exported"); `make verify` fails on an added import
   line naming several modules or a global instance without its reason.

3. **Land on the hierarchy.** Before writing a definition, find the
   row in its section file under `docs/concept-map/` and the existing
   Quince definition it refines
   ([hierarchy.md](../standards/hierarchy.md)). To learn what a module
   or a name offers, use the `rocq-search` skill: `About` prints a
   declaration's statement without its proof, and `Search _ inside
   Quince.Dir.File` lists a module's declarations with their types.

4. **State before proving.** Write the definitions and the theorem
   statement with `Proof. Admitted.` and a `(* TODO: stuck *)` marker,
   compile, and fix the statement until it typechecks. Add an `Example`
   for any new definition.

5. **Translate vocabulary.** The common substitutions:

   | Upstream | Quince |
   | --- | --- |
   | Stdlib `R`, `Rplus`, ... | `R` of `Quince.Reals.Axioms` (the Dedekind cuts, re-exported), `+` in `hierarchy_scope` |
   | `ring`, `field` | `cring_paths`, `cfield_paths` (`Quince.Hierarchy.CRingTactic`, `CFieldTactic`) |
   | Stdlib `sum_f_R0` and the `PartSum` lemmas | `Quince.Reals.Sum`, same names, over `sum_range` |
   | `field; split; lra` | `cfield_lra` |
   | `lra` on an inequality | `linarith`, `positivity`, or the lemmas in `Quince.Reals.Order` |
   | UniMath `∑`, `×`, `∥ ∥` | `sig`/`{x : A & B}`, `*`, `merely` |
   | UniMath `isaprop`, `isaset` | `IsHProp`, `IsHSet` |
   | UniMath `hProp`-valued relation | `Relation X` plus an `IsHProp` context |
   | Stdlib `eq`, `eq_refl` | path `=`, `idpath` |

6. **Prove interactively.** Step through with coq-lsp. When a step
   needs a fact not in Quince, add it as a helper lemma in the lowest
   layer that can state it, not inline. Before writing any helper
   lemma, search for its statement (the `rocq-search` skill, or
   `Search` through `rocq_query`), in `Hierarchy/` first, then in the
   layers the file may import; when a generic lemma exists, use it at
   the type in hand and do not prove a copy. `make verify` fails on a
   name declared in two files ([naming.md](../standards/naming.md)) and
   on a duplicated or carrier-packing structure
   ([hierarchy.md](../standards/hierarchy.md)).

7. **Record the metrics** in the header's `Provenance:` line
   ([file-layout.md](../standards/file-layout.md), item 4): the source,
   module and commit, the upstream line count and one of `mechanical`
   (import and tactic renames only), `adapted` (new helper lemmas, same
   proof shape) or `reproved` (different proof), or `Provenance:
   original.` when no upstream proof was adapted. These show how much
   adaptation each source needed. Then run `python3 scripts/ledger.py
   --write`, which regenerates the ledger's tables from the headers. No
   Quince line count is recorded, because every refactor would make it
   stale.

8. **Verify, check, commit.** `git add` every new file first, since
   `check_standards` reads `git ls-files`. Run
   `python3 scripts/verify.py` in the foreground, then go through the
   [review checklist](review-checklist.md), then commit the `.v` file,
   the regenerated ledger, and the concept map's state change together. Do not
   background `make verify` and poll its log. After a change low in the
   import graph the run can take most of its bound; the pitfalls file
   on builds says what to do when it times out twice.

If a port stalls after several attempts, keep its `Admitted` with the
marker, add a line to `docs/process/backlog.md` naming what was tried,
and commit it, so the next session starts from the stuck point and not
from scratch.
