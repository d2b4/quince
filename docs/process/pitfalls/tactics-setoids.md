# Pitfalls: Other tactics: partial setoids and hyperdoctrines

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `Trunc_rec` into an inclusion read off an equation of partial setoid
  morphisms: the fibres' `≤` of `Logic/Hyperdoctrine` is not assumed
  propositional, so it comes `merely`. Assume `forall c (x y : P c), IsHProp
  (x ≤ y)` and eliminate with `Trunc_rec (IsTrunc0 := hle _ _ _) idmap`
  (2026-10-31).
- `Build_PsMorphism tz PB _ _ ρ h` failing on the law `h`, `ps_pair_at tz PB
  D _ _ u v` stalling, or `hd_times_pr1 _ _ _` under `^` or `ap` failing
  with a mismatch at `?BP ?b0 ?s`: unification picks the wrong partial
  setoids when their objects are holes, since partial setoids on one object
  share `ps_ob`. Write the setoids out and name `(X := …)`; for
  `ps_pair_at`, `ob (prod_partial_setoid ..)` reduces only once `?W` is
  known, so name the factors; to fix `pbpr1`'s objects, ascribe `(pr2 : hom
  (prod A B) B)`; give `hd_times_pr1` all three, `hd_times_pr1
  (pbprod_binproduct tz PB) XY s` (2026-10-31).
- `@cat_comp PSC` finding no `CatComp` outside `Logic/PartialSetoidProduct`,
  or `Qed` failing with "Case analysis on private inductive
  Core.Trunc.Trunc" on a path between `ps_hom_exp_comm h` and a `cat_comp`
  that typechecked by `exact (ap ...)`, since conversion unfolds into the
  quotient: compose partial setoid morphisms with `ps_hom_comp tz PB D`,
  after `unfold ps_hom_exp_comm, bp_map` in the second case (2026-10-31).
- "Could not find an instance for ?imp0" (or `?ex0`, `?all0`), for a
  definition taking the Heyting operations but not `D`, named from another
  file: give `(imp0 := imp0) (ex0 := ex0) (all0 := all0)`. A Bool `Example`
  that does not compute with `imp0` as `fun _ => Heyting.himp`, since search
  finds other instances: write `fun _ => @Heyting.himp Bool meet_bool
  join_bool top_bool bot_bool Heyting.isheytingalgebra_bool` (2026-10-31).
- `pose (h := le_trans meet_r (fst ...))`, "Cannot infer this placeholder":
  state the bound in `lazymatch goal with |- ?L ≤ _ => assert (h : L ≤ ...)
  by exact ... end` (2026-10-31).
- `rd_rcomp_dom`, `rd_rcomp_total`, `rd_rcomp_single` given an
  `RFunctional`: they take derivations, since a converse `rconv φ` is a
  factor of a coequalizer's mediating map but is not single-valued
  (2026-10-30).
