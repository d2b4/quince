# Porting workflow

For one file from an already-selected source.

1. **Read the statement upstream.** Identify the mathematical content,
   the hypotheses, and the proof's main steps. Note which tactics or
   library facts it uses. For a node whose map row links a hint in
   `docs/hints/`, read the hint first, and update it in the same commit
   if the batch departs from it.

2. **Write the header first.** Create `theories/<Subject>/<Name>.v`
   starting with the docstring described in
   `docs/standards/file-layout.md`: content, source (module, author,
   identifier), layer, and a `License:` line. dune picks
   the file up; `_CoqProject` lists no files.

3. **Land on the hierarchy.** Before writing a definition, find the
   node in its section file under `docs/concept-map/` and the existing
   Quince definition it refines. A new structure is an `IsX` class over
   an explicit carrier per `docs/standards/hierarchy.md`; a file never names a declaration
   from above the kernel line in `docs/standards/kernel.md`.
   To learn what a module or a name offers, use the `rocq-search`
   skill (`.claude/skills/rocq-search/SKILL.md`): `About` prints a
   declaration's statement without its proof, and `Search _ inside
   Quince.Dir.File` lists a module's declarations with their types,
   in place of reading `theories/` with sed, cat or grep.

4. **State before proving.** Write the definitions and the theorem
   statement with `Proof. Admitted.` and a `(* TODO: stuck *)` marker,
   compile, and fix the statement until it typechecks. Add an `Example`
   for any new definition.

5. **Translate vocabulary.** The common substitutions:

   | Upstream | Quince |
   | --- | --- |
   | Stdlib `R`, `Rplus`, ... | `Quince.Reals.Axioms` `R`, `+` in `hierarchy_scope` |
   | `ring`, `field` | `cring_paths`, `cfield_paths` (`Quince.Hierarchy.CRingTactic`, `CFieldTactic`) |
   | Stdlib `sum_f_R0` and the `PartSum` lemmas | `Quince.Reals.Sum`, same names, over `sum_range` |
   | `field; split; lra` | `cfield_lra` |
   | `lra` on an inequality | lemmas in `Quince.Reals.Order` |
   | UniMath `∑`, `×`, `∥ ∥` | `sig`/`{x : A & B}`, `*`, `merely` |
   | UniMath `isaprop`, `isaset` | `IsHProp`, `IsHSet` |
   | UniMath `hProp`-valued relation | `Relation X` plus an `IsHProp` context |
   | Stdlib `eq`, `eq_refl` | path `=`, `idpath` |

6. **Prove interactively.** Step through with coq-lsp. When a step
   needs a fact not in Quince, add it as a helper lemma in the lowest
   layer that can state it, not inline. Before writing any helper
   lemma, search for its statement (`Search` through `rocq_query`, or
   in the editor), in `Hierarchy/` first, then in the layers the file
   may import; when a generic lemma exists, use it at the type in
   hand instead of proving a copy. `make verify` fails on a name
   declared in two files that `scripts/duplicate_names.txt` does not
   list (`docs/standards/naming.md`), and on a `Class` or `Record`
   whose fields are another's, up to names, that
   `scripts/duplicate_structures.txt` does not list, and on a
   `Class` with a field that is a type, or a `Record` with one beside
   a law field of its own, that `scripts/packed_carriers.txt` does not
   list (`docs/standards/hierarchy.md`).

7. **Record the metrics** in the ledger row, in the file under
   `docs/sources/ledger/` that the index `docs/sources/ledger.md` names: the upstream line count and one of `mechanical` (import and tactic renames
   only), `adapted` (new helper lemmas, same proof shape), or
   `reproved` (different proof). These show how much adaptation
   each source needed. A row records no Quince line count: since
   2026-10-20 it is left out, because every refactor made it stale.

8. **Run `make verify`**, then the review checklist, then commit the
   `.v` file, the ledger row, and the concept
   map's state change together. Run it as `python3 scripts/verify.py`,
   in the foreground: it runs `make verify` under a 570 s timeout,
   prints only the failing lines and one summary line (exit status,
   time, log path, last line of output), and exits as `make verify`
   does, or 124 on a timeout; run it once more after a 124, since dune
   keeps what it built. Do not background `make verify` and poll its
   log. On a built tree it takes about 7 s, of which the standards and
   assumption checks about 5 s, so there is no changed-files shortcut
   (timed 2026-10-23).

If a port stalls after several attempts, keep its `Admitted` with the
marker, add a line to `docs/process/backlog.md` naming what was tried,
and commit it, so the next session starts from the stuck point rather
than from scratch.
