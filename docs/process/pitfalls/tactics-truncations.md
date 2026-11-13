# Pitfalls: Other tactics: truncations, destruct and induction

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `strip_truncations` strips every truncated hypothesis, not only the one
  meant, including class instances, `IsCompactlySupported`, a whole
  `mm_halts` hypothesis, a section variable; and elements of a free module
  or a quotient, both truncations. The next lemma fails with "depends on the
  variable ... which is not declared in the context" or a mismatch. Strip
  one with `refine (Trunc_rec _ h). clear h. intros [...]`, or `revert h.
  apply Trunc_rec. intros [x hx].`, and revert quotient elements first
  (2026-11-05).
- `strip_truncations`, "Failed to progress". The goal is not a truncation: a
  dependent product, as `little_o f g`, needs `intros eps he` first. The
  goal has no `IsHProp` instance: give the class one where it is defined,
  as `Tensor/Multilinear.ishprop_ismultilinear` and
  `Tensor/Alternating.ishprop_isalternating` do (since batch 187), or prove
  the proposition first with `pose proof`. The hypothesis is a `pose`d
  definition (use `pose proof ... as b`, or `clearbody b`), or another
  hypothesis's type mentions it (`change` that type to drop the dependency)
  (2026-11-05).
- `destruct p` for a path whose right end is a closed term, as `p : k = 0`
  from `path_zero_leq_zero_r` or `path_ishprop p idpath`: it generalizes
  that end, so every `0` (every `idpath` of the type) in the goal becomes
  the variable. Destruct `p^` (`path_ishprop idpath p`), or `k` itself and
  refute with `not_lt_zero_r`, or `rewrite`. State a lemma's hypotheses as
  `t = x`, with the variable on the right, and pass `p^`. When one
  direction leaves `x` behind, try the other (2026-10-31).
- `destruct` of a path whose end is a projection, `(Za; x).1`: it
  substitutes nothing useful, or "Abstracting over the terms … leads to a
  term … which is ill-typed". `simpl in pT` first, or give the ends, `pose
  proof (pdef_unique (x := Za) (y := B) h h') as e; destruct e`
  (2026-10-29).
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
  "Cannot remove l", leaving `l` in both cases: use `simple_list_induction l
  h t IH`, or `induction l as [| h t IH] using list_rect` (2026-10-30).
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
