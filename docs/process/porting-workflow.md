# Porting workflow

For one file from an already-selected source.

1. **Read the statement upstream.** Identify the mathematical content,
   the hypotheses, and the proof's main steps. Note which tactics or
   library facts it leans on.

2. **Write the header first.** Create `theories/<Subject>/<Name>.v`
   starting with the docstring described in
   `docs/standards/file-layout.md`: content, source (module, author,
   identifier), layer, dependencies. Add the file to `_CoqProject`.

3. **State before proving.** Write the definitions and the theorem
   statement with `Proof. Admitted.` and a `(* TODO: stuck *)` marker,
   compile, and fix the statement until it typechecks. Add an `Example`
   for any new definition.

4. **Translate vocabulary.** The common substitutions:

   | Upstream | Quince |
   | --- | --- |
   | Stdlib `R`, `Rplus`, ... | `Quince.Reals.Axioms` `R`, `+` in `R_scope` |
   | `ring`, `field` | `ring_paths`, `field_paths` |
   | `field; split; lra` | `field_lra` |
   | `lra` on an inequality | lemmas in `Quince.Reals.Order` |
   | UniMath `∑`, `×`, `∥ ∥` | `sig`/`{x : A & B}`, `*`, `merely` |
   | UniMath `isaprop`, `isaset` | `IsHProp`, `IsHSet` |
   | UniMath `hProp`-valued relation | `Relation X` plus an `IsHProp` context |
   | Stdlib `eq`, `eq_refl` | path `=`, `idpath` |

5. **Prove interactively.** Step through with coq-lsp. When a step
   needs a fact not in Quince, add it as a helper lemma in the lowest
   layer that can state it, not inline.

6. **Record the metrics** in the ledger row: upstream line count, Quince
   line count, and one of `mechanical` (import and tactic renames
   only), `adapted` (new helper lemmas, same proof shape), or
   `reproved` (different proof). These numbers are what the next
   source-selection decision reads.

7. **Run `make verify`**, then the review checklist, then commit the
   `.v` file, the `_CoqProject` line, and the ledger row together.

A port that stalls after several attempts keeps its `Admitted` with the
marker, gets a row in `docs/process/backlog.md` naming what was tried,
and is committed so the next session starts from the stuck point rather
than from scratch.
