# Pitfalls: ring_paths and field_paths

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `ring_paths` or `cring_paths`, "not a valid ring equation", or
  `cring_paths` failing at `vm_compute` with two different atom lists, when
  the two sides agree only up to conversion: a `set` or `pose` name on one
  side (`B := eps / (Q + 1) * nV h`), which ring takes as one atom and its
  body as others; a hidden type argument (`inr` at `Fin (nat_add l k)`
  against `Fin (l + k)`); a term kept after `generalize`; a beta-redex
  `(fun n => ...) N` left by `rewrite Csum_S` or `Csum_0`. `unfold` the name
  first (`by (unfold B; ring_paths)`), `cbn beta` a redex, or state the
  regrouping as a lemma over variables, `assert (q : forall N S : R, N * (L
  * S * (b - a)) = N * (L * (b - a)) * S) by (intros; ring_paths)`, and
  close with `rewrite <- q` or `exact (q _ _)`, which unifies up to
  conversion (2026-11-07).
- `ring_paths`, "not a valid ring equation", on a side that only reduces to
  a ring term: `sum_fin 0 _`, `scalar r x` at `Scalar R R`, a module
  operation on `fvec` as in `(y + scalar t (fbasis 1 i)) j`, the vector sums
  `cbn` leaves in `ffnet_eval`. `cbn` and `unfold scalar` do not help.
  `change` the goal to the written form (`0`, `r * x`, `y j + t * 1`). A
  `1 * X.1 f` from a projection such as `fst X.2 f g 1 1` wants `rewrite
  !Rmult_1_l`; `U i k` for `U` a `matrix (R := R)`, `linarith` (2026-11-05).
- `ring_paths`, "not a valid ring equation", on `pow x (S n)` for a variable
  `n`: `rewrite pow_S` first. On an equation needing `2 * / 2 = 1`, as `3 *
  e / 2 = e / 2 + e`: `field_paths` (2026-10-24).
- `ring_paths`, "not a valid ring equation", after `rewrite <- (lemma : ...
  = 1)` or `rewrite <- (Rabs_pos_eq 2 _)`: the rewrite also changed other
  numerals and denominators. Use `refine (_ @ lemma)`, or assert the one
  equation you want (2026-11-06).
- `ring_paths`, `field_paths`, `rewrite` ("Found no subterm"), `refine`,
  `reflexivity`, `fsum_ext` ("Unable to unify"), on sums that print alike:
  `fsum` carries different `IsCommutativeMonoid` instance terms. Search over
  `R` gives `iscommutativemonoid_isabgroup` (`Reals/Axioms`' hint at priority
  0), so a sum written over `R` meets `fsum_mult_l` and the other ring lemmas
  of `Combinatorics/FiniteSumRing` as one atom. A lemma over a module, such as
  `multilinear_expand` at `N := R`, carries `iscommutativemonoid_abgroup`. The
  instance is a proposition: match both `@fsum _ _ _ ?i _ _ _` and `destruct
  (path_ishprop i j)`. If convertible, `set (s := fsum x)` also folds both,
  since `set` matches up to conversion, and `Rle_trans _ _ _ (Rle_of_eq _ _
  (lemma …)) _` replaces `rewrite` (2026-11-06).
- `rewrite <- (fsum_zero (X := X))`, "Could not find an instance", `?H : Plus
  R`: the operations are unknown when search runs, so `Reals/Axioms`' hint does
  not match, even with `(A := R)`. Import `Probability/FiniteSpace`, whose
  `R_plus_commonoid` unifies with them, or `refine (transport (fun z => z ≤ _)
  (fsum_zero (A := R) (X := X)) _)` (2026-11-06).
- `field_paths` leaves side goals `Logic.not (Req x 0)`, with two
  denominators one goal `Logic.and (Logic.not (Req a 0)) (Logic.not (Req b
  0))`, nested in an order of its own and in its own normal form: `R1` for
  `1`, `2` as `Rplus R1 R1`, `3` as `Rplus R1 (Rplus R1 R1)`, `4` as `Rmult
  (Rplus R1 R1) (Rplus R1 R1)`, `2 * 3 * 4` as `2 * (2 * (2 * 3))`.
  `linarith` does not read `R1` as `1`, so it cannot close `Logic.not (Req
  (R1 + y) 0)`. Close each with `Rlt_Req_neq'` and a positivity fact:
  `exact (Rlt_Req_neq' _ h)` for `h : 0 < 1 + y`, `exact (Rlt_Req_neq' _
  (ltac:(linarith) : 0 < 1 + G x0))`, `exact (Rlt_Req_neq' _ Rlt_0_2)`,
  `Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2` for `4`, `split; first [...]` for
  the conjunction; `R1 ≠ 0` is `Req_1_neq_0`, and a path `h : x <> 0`
  converts by `Reciprocal.neq_not_Req` (2026-11-12).
- `field_lra` leaves a goal, or `assert ... by field_lra` says "Proof is not
  complete", when the nonzero facts it needs are not hypotheses as it wants
  them: `solve_nonzero` leaves `R1`, `1 + G x0`, `Rmax 1 y`; on `eps / 2 * m
  * / m = eps / 2` with `0 < m` in context; on a denominator `sin y * sin y`
  with only `0 < sin y * sin y`, since it wants each factor apart from zero.
  State the identity over variables, `forall k m : R, 0 < m -> k * m * / m =
  k`, and apply it; or name the product with `pose (c := ...)`, restate the
  goal over `c` and `clearbody c` first (2026-11-06).
- `ring_paths` or `field_paths` not finishing within 60 s at numerals such
  as `1600` and `40`, in a proof that took under a second at `100` and `10`:
  keep numerals small and scale afterwards (2026-10-24).
- `cring_paths` inside a cast, `(ltac:(cring_paths) : T)`, failing with
  "Unable to unify `R_inv n`" or leaving a `rewrite` with "Found no subterm
  matching": `T`'s operation instances were still evars, and since an
  operation class is a function type the unifier solved `?i` in
  `@inv A ?i y` by abstraction. `cring_paths` now solves them by typeclass
  search first (`cring_resolve`); a tactic that reifies goals with such
  evars needs the same (2026-11-16).
- A scratch copy of `MDP/SampleBudgetBound` killed with status 137 under
  `MemoryMax=2G` after a tactic change: the file needs 2.10 GB unchanged
  (2.16 GB with `cring_paths`). Measure the original's peak with
  `/usr/bin/time -f %M` under a 4G cap before calling a change a blowup
  (2026-11-16).
- A check `assert_succeeds tac`, or `tryif (tryif tac then fail else idtac)
  then fail else idtac`, keeping the goal closed when `tac` closes every
  goal: `then fail` runs `fail` on no goals, which succeeds. Use `gfail`,
  which fails with no goals (2026-11-16).
- A continuation passed to a recursive Ltac (`cfield_assert D cfield_main`)
  running at once, on the original goal: an argument that names a
  tactic beginning with `match goal` is evaluated when passed. Call it
  by name at the base case instead (2026-11-16).
- `match goal with h : lt ?z ?t |- ?t <> ?z` missing `Rlt_0_2`: its type
  carries a cast `(2 : R)`, and Ltac's patterns compare syntactically.
  Use `refine (fun p => ne_of_lt z t _ p^); assumption`, which compares
  by conversion (2026-11-16).
- "The reference Logic.False was not found" in a file that imports no Stdlib module,
  after migrating files below it from `q_ring`, `int_ring` or `field_paths` to
  `cring_paths` and dropping their Stdlib imports: the file had Rocq's own `Logic`
  only through those imports. State the goal with HoTT's `Empty`, or import what it
  names; do not add a Stdlib import back (`Numbers/LinarithTests`, 2026-11-16).
- `q_field`'s side goal `Logic.not (Qeq q 0)` becomes `q <> 0` under `cfield_paths`:
  `exact (Q_pos_ne_zero _ hq)` replaces `intro h. exact (match Q_pos_ne_zero _ hq
  (Qeq_paths _ _ h) with end)`, and `Q_two_neq` replaces `Q_two_Qneq`. Several
  conditions come as one product: `split; apply Q_pos_ne_zero; assumption`
  (2026-11-16).
- `cring_paths` reads atoms syntactically: after `set (y' := fun j => y (inl j))`, or
  when one side was elaborated with `Fin` unfolded to its `fix`, `y (inl j)` on the
  two sides are different atoms and the call fails with a `Hierarchy.List.cons`
  mismatch. Prove the identity as a small lemma over plain variables
  (`plus_mult_zero_r (u t : R) : u + t * 0 = u` in `Analysis/MultiDeriv`) and
  `apply` it, or close with `exact (Rmult_comm _ _)`; `linarith` has the same
  trouble with two elaborations of one `sum_fin`, where
  `refine (Rle_trans _ _ _ X _)` and a `change` to the `set` name help (2026-11-16).
- "The term \"1\" has type `Hierarchy.List.cons …` while it is expected to have type …"
  from `ltac:(cring_paths)` passed as the pointwise hypothesis of a lemma such as
  `sum_eq`, `RiemannInt_ext` or `derivable_pt_lim_ext`: the goal is
  `(fun i => …) i = (fun i => …) i`, which Stdlib's `ring` beta-reduced and
  `cring_paths` reads as two atoms. Write `ltac:(cbv beta; cring_paths)`
  (`Analysis/CauchyProduct`, `Taylor`, `IntegralReflect`, 2026-11-17).
- Moving a `field_paths` call to `cfield_paths`, the side goal differs in three ways
  (`Analysis/`, 2026-11-17). The factors come in another order: swap the pair, or
  write `repeat split; first [exact (Rlt_neq _ h1) | exact (Rlt_neq _ h2)]`. Numerals
  stay as written, so `4` is `1 + (1 + (1 + 1))` and `0 < 2 * 2` does not prove it;
  `pose proof Rlt_0_1. repeat split; apply Rlt_neq; linarith.` covers numerals and
  sums such as `1 + 0`, and `Rplus_lt_0_compat _ _ Rlt_0_1 (Rplus_lt_0_compat _ _
  Rlt_0_1 Rlt_0_2) : 0 < 4` serves where `linarith` is not imported. A factor `1` in
  a product is dropped, so an `exact (Rlt_neq _ Rlt_0_1)` left after it fails with
  "0 goals are focused"; a composite factor such as `1 + (1 - g) / (2 * g)` appears
  where `field` simplified it away.
- `cfield_paths` running for minutes (no error, the build times out) where `field`
  took a second: the cross-multiplied normal form grows with every distinct
  denominator and nested inverse (`Analysis/LnRatioBounds`, a derivative over
  `3`, `1 + t`, `1 - t` and `(1 + t) * (1 - t)`; an identity in `/ (2 * s + 1)` with
  `t * t * t` over `t * t`). Rewrite products of denominators into one form first
  (`rewrite <- !e` there took it to 5 s), or prove the identity in steps, each
  `cfield_paths` over few denominators, joined by `cring_paths`. Find the call with
  truncated copies under `timeout`, not by rebuilding the file.
