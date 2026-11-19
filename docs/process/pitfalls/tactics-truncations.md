# Pitfalls: Other tactics: truncations, destruct and induction

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `strip_truncations`, "depends on the variable ... which is not declared
  in the context" or a mismatch in the next lemma: it strips every
  truncated hypothesis, not only the one meant, including class instances,
  section variables, and elements of a free module or a quotient, both
  truncations. Strip one with `revert h. apply Trunc_rec. intros [x hx].`
  (or `refine (Trunc_rec _ h). clear h.`), and revert quotient elements
  first (2026-11-05).
- `strip_truncations` saying "Failed to progress", or `Trunc_rec` not
  reaching the goal. Find which of these holds:
  - the goal is not a truncation: a dependent product, as `little_o f g`,
    needs `intros eps he` first;
  - the goal has no `IsHProp` instance: give the class one where it is
    defined, as `ishprop_ismultilinear` does, or prove the proposition
    first with `pose proof`. `IsContinuous g` has none by itself: in a
    metric space `rewrite (open_metric_at d U); exact _` proves
    `IsHProp (is_open U)`, then `unfold IsContinuous; exact _`, and
    `ContinuousMap.ishprop_iscontinuous` needs `IsTopology` instances;
  - the hypothesis is a `pose`d definition (use `pose proof ... as b`, or
    `clearbody b`), or another hypothesis's type mentions it (`change`
    that type to drop the dependency);
  - with a goal `N (op g.1 (op n.1 (inv g.1)))`, `N` a subgroup and `g`
    in a subgroup's carrier, it failed although `Trunc_rec` finds the
    instance: `revert q; apply Trunc_rec; intros [h [m [[ph pm] q]]]`
    works (`Algebra/NormaliserSecondIso`).
  (2026-11-14)
- `destruct p` for a path whose end is not a variable. A closed end, as
  `p : k = 0` from `path_zero_leq_zero_r` or `path_ishprop p idpath`, is
  generalized, so every `0` (every `idpath` of the type) in the goal
  becomes the variable: destruct `p^` (`path_ishprop idpath p`), or `k`
  itself and refute with `not_lt_zero_r`, or `rewrite`; state a lemma's
  hypotheses as `t = x`, with the variable on the right, and pass `p^`. A
  projection end, `(Za; x).1`, substitutes nothing useful, or "Abstracting
  over the terms … leads to a term … which is ill-typed": `simpl in pT`
  first, or give the ends, `pose proof (pdef_unique (x := Za) (y := B) h
  h') as e; destruct e`. When one direction leaves `x` behind, try the
  other (2026-10-31).
- `destruct t as [a b] eqn:e`, a syntax error, and `rewrite <- p at 1`,
  "Setoid library not loaded", under `-noinit`: `recall (f x) as c eqn:e.
  rewrite e. destruct c`, or `set (ab := t) in h` with `fst ab`, and
  `transport (fun w => ...) p` for one occurrence (2026-10-31).
- `destruct` of a pair with no `as`, "Illegal application ... The expression
  fst of type ...": its parts are named `fst` and `snd`, shadowing the
  projections. Name them (2026-10-24).
- `intros [v [q _]]`, "This variable is used in conclusion": `_` clears a
  variable the goal mentions. Name it (2026-10-30).
- `induction l` on a `Hierarchy/List` list with a goal `_ <= _`, warning
  "Cannot remove l", leaving `l` in both cases, or, when the pattern names
  `l` again, "l is already used": use `simple_list_induction l
  h t IH`, or `induction l as [| h t IH] using list_rect`. Met again in
  the scratch trial of a stable `Rle` (a `Set`-valued `≤`), where
  `revert`ing the later binders first also worked (2026-11-19).
- `generalize (F x)` then `destruct`, for a path `F x = x` built by
  recursion, ill-typed: after `cbn`, `F x` is an unfolded `fix` in implicit
  arguments that `generalize` misses. State each transport lemma over a
  generic `e : X = A`, prove by `destruct e`, apply at the recursive path,
  with `cbn [f]` (2026-10-30).
- Eliminating `Empty`. `exfalso`, "has type Empty while it is expected to
  have type Logic.False": `apply Empty_rec`, or end with `elim (... :
  Empty)`. `fun _ i => match i with end` for `forall x, InList x nil -> Q
  x`, "matching with no clauses on a term unknown to have an empty
  inductive type": annotate the argument, `fun ψ (i : InList ψ nil) =>
  Empty_rec i` (2026-10-30).
- `related_quotient_paths`: `Colimits.Quotient` is not effective for free,
  giving `R a b` from `class_of R a = class_of R b` only under `Univalence`,
  for a mere, symmetric, transitive, reflexive `R`. For a relation that is
  not mere, get `merely` it by recursion into `HProp` (`isset_HProp`), as
  `ps_class_path_le` does. Where it is `Type`-valued, prove uniqueness
  through an η-equation on classes and an equation from one derivation, as
  `rt_pair_eta` and `rt_eq_of_deriv` do (2026-10-31).
- `strip_truncations` strips every hypothesis whose type unification
  can reduce to a truncation, through any definition: with `R` the cuts
  and `Rlt` the cuts' order, `merely {q & ...}`, a hypothesis `0 < e`
  came out as `{q : Q & ...}` and no longer matched `0 < ?x`.
  Reals/Dedekind therefore wraps the order in a record; `Opaque` does
  not stop unification (2026-11-18).
