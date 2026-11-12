# Pitfalls: Other tactics: partial setoids and hyperdoctrines

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `Trunc_rec` into an inclusion read off an equation of partial setoid
  morphisms: the fibres' `≤` of `Logic/Hyperdoctrine` is not assumed
  propositional, so it comes `merely`. Assume `forall c (x y : P c), IsHProp
  (x ≤ y)` and eliminate with `Trunc_rec (IsTrunc0 := hle _ _ _) idmap`
  (2026-10-31).
- `{z0 : C}` for the terminal object: the partial-setoid files name it `z`,
  so a term argument `z` fails with "z is already used" (2026-10-31).
- Unification picks the wrong partial setoids, or stalls, when their
  objects are left as holes: partial setoids on one object share `ps_ob`.
  `Build_PsMorphism tz PB _ _ ρ h` fails on the law `h`: write the setoids
  out and name `(X := …)`. `ps_pair_at tz PB D _ _ u v`: `ob
  (prod_partial_setoid ..)` reduces only once `?W` is known, so name the
  factors; to fix `pbpr1`'s objects, ascribe `(pr2 : hom (prod A B) B)`.
  `hd_times_pr1 _ _ _` under `^` or `ap`, a mismatch at `?BP ?b0 ?s`: give
  all three, `hd_times_pr1 (pbprod_binproduct tz PB) XY s` (2026-10-31).
- `@cat_comp PSC` outside `Logic/PartialSetoidProduct`, no `CatComp`:
  compose with `ps_hom_comp tz PB D` (2026-10-31).
- The Heyting operations `imp0`, `ex0`, `all0` as instances. "Could not
  find an instance for ?imp0", for a definition taking them but not `D`,
  named from another file: give `(imp0 := imp0) (ex0 := ex0) (all0 :=
  all0)`. A Bool `Example` not computing with `imp0` as `fun _ =>
  Heyting.himp`, since search finds other instances: write `fun _ =>
  @Heyting.himp Bool meet_bool join_bool top_bool bot_bool
  Heyting.isheytingalgebra_bool` (2026-10-31).
- `Qed`, "Case analysis on private inductive Core.Trunc.Trunc", on a path
  between `ps_hom_exp_comm h` and a `cat_comp` that typechecked by `exact
  (ap ...)`: conversion unfolds into the quotient. `unfold ps_hom_exp_comm,
  bp_map` first and compose with `ps_hom_comp` (2026-10-31).
- `pose (h := le_trans meet_r (fst ...))`, "Cannot infer this placeholder":
  state the bound in `lazymatch goal with |- ?L ≤ _ => assert (h : L ≤ ...)
  by exact ... end` (2026-10-31).
- `rd_rcomp_dom`, `rd_rcomp_total`, `rd_rcomp_single` take derivations, not
  `RFunctional`: a converse `rconv φ` is a factor of a coequalizer's
  mediating map but is not single-valued (2026-10-30).
