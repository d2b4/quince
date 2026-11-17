# Pitfalls: ring_paths and field_paths

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `ring_paths` or `cring_paths`, "not a valid ring equation"; `cring_paths`
  failing at `vm_compute` with two different atom lists or a
  `Hierarchy.List.cons` mismatch; or "The term \"1\" has type
  `Hierarchy.List.cons …` while it is expected to have type …" from
  `ltac:(cring_paths)`: the two sides agree only up to conversion, and the
  tactics read atoms syntactically, `cring_paths` more strictly than Stdlib's
  `ring`. The causes met: a `set` or `pose` name on one side and its body on
  the other (`B := eps / (Q + 1) * nV h`, `set (y' := fun j => y (inl j))`); a
  hidden type argument (`inr` at `Fin (nat_add l k)` against `Fin (l + k)`, or
  `Fin` unfolded to its `fix` on one side); a term kept after `generalize`; a
  beta-redex `(fun n => ...) N` left by `rewrite Csum_S` or `Csum_0`, or the
  goal `(fun i => …) i = (fun i => …) i` of a pointwise hypothesis passed to
  `sum_eq`, `RiemannInt_ext` or `derivable_pt_lim_ext`, which `ring`
  beta-reduced. `unfold` the name first (`by (unfold B; ring_paths)`); `cbn
  beta` a redex, and write `ltac:(cbv beta; cring_paths)` for a pointwise
  hypothesis; or state the identity as a lemma over plain variables, `assert
  (q : forall N S : R, N * (L * S * (b - a)) = N * (L * (b - a)) * S) by
  (intros; cring_paths)`, and close with `rewrite <- q` or `exact (q _ _)`,
  which unify up to conversion. `linarith` has the same trouble with two
  elaborations of one `sum_fin`; `refine (Rle_trans _ _ _ X _)` and a `change`
  to the `set` name help there (2026-11-17).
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
- `field_paths` and `cfield_paths` leave the nonzero conditions of the
  denominators as side goals, each in a form of its own. `field_paths` gives
  `Logic.not (Req x 0)`, two denominators as one goal `Logic.and (Logic.not
  (Req a 0)) (Logic.not (Req b 0))`, nested in its own order and normal form:
  `R1` for `1`, `2` as `Rplus R1 R1`, `3` as `Rplus R1 (Rplus R1 R1)`, `4` as
  `Rmult (Rplus R1 R1) (Rplus R1 R1)`, `2 * 3 * 4` as `2 * (2 * (2 * 3))`.
  `linarith` does not read `R1` as `1`, so it cannot close `Logic.not (Req (R1
  + y) 0)`; close each with `Rlt_Req_neq'` and a positivity fact, `exact
  (Rlt_Req_neq' _ h)` for `h : 0 < 1 + y`, `exact (Rlt_Req_neq' _ Rlt_0_2)`,
  `Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2` for `4`, `split; first [...]` for
  the conjunction; `R1 ≠ 0` is `Req_1_neq_0`, and a path `h : x <> 0`
  converts by `Reciprocal.neq_not_Req`. `cfield_paths` gives paths `x <> 0`,
  differing from `field_paths`' in three ways when a call moves. The factors
  come in another order: swap the pair, or write `repeat split; first [exact
  (Rlt_neq _ h1) | exact (Rlt_neq _ h2)]`; in a file importing `Reals/Positivity`,
  `repeat split; positivity` closes the product whatever its order and
  numerals, from hypotheses `0 < t` (70 calls in `DeepLearning/`,
  2026-11-17), and `Rlt_neq_neg` gives `x <> 0` from `x < 0`. It does not
  close `1 - 0 <> 0` (`apply Rlt_neq; refine (Rlt_rewrite_r _ Rlt_0_1);
  cring_paths` does), does not read `(0 < m)%nat` for `INR m`, and knows `exp`
  only where `Analysis/PositivityFunctions` is imported: keep `Rlt_neq _
  (INR_pos m hm)` and `Rlt_neq _ (exp_pos _)` there (`Learning/`, 2026-11-17).
  Nor does it close a factor whose sign follows from hypotheses by
  arithmetic, as `1 - / 2 <> 0` or `x <> 0` from `0 < C` and `C < x`;
  `repeat split; first [positivity | apply Rlt_neq; assumption | apply
  Rlt_neq; linarith]` closes these, and a factor positive by a named lemma
  keeps `exact (Rlt_neq _ (lemma_pos N))` (`MDP/`, 2026-11-17).
  `repeat split; apply Rlt_neq; first [assumption | linarith]` replaces
  hand-written lists such as `first [exact h | exact Rlt_0_2 | change (0 <
  2 * 3); linarith]`, whose order and numerals no longer match. A quotient
  by `1` or by a factor already proved leaves no side goal, so a discharger
  after the call fails with "0 goals are focused"; drop it. A
  `rewrite (ltac:(unfold d; cring_paths) : ...)` for a `set` variable `d`
  failed to typecheck in `MDP/ReturnVariance`, and `assert (e : ...) by
  (unfold d; cring_paths). rewrite e.` closes it (2026-11-17).
  A path hypothesis `h : x <> 0` closes `cfield_paths`' side goal as it
  stands; `exact (neq_not_Req _ _ h)`, written for `field_paths`, fails
  (`Differential/LagrangeMultiplier`, 2026-11-17).
  Numerals stay as written, so `4` is
  `1 + (1 + (1 + 1))` and `0 < 2 * 2` does not prove it; `pose proof Rlt_0_1.
  repeat split; apply Rlt_neq; linarith.` covers numerals and sums such as `1
  + 0`, and `Rplus_lt_0_compat _ _ Rlt_0_1 (Rplus_lt_0_compat _ _ Rlt_0_1
  Rlt_0_2) : 0 < 4` serves where `linarith` is not imported. A factor `1` in a
  product is dropped, so an `exact (Rlt_neq _ Rlt_0_1)` left after it fails
  with "0 goals are focused"; a composite factor such as `1 + (1 - g) / (2 *
  g)` appears where `field` simplified it away (2026-11-17). For such a
  factor, rewrite it to one quotient before the call, `assert (e : 1 + a /
  b = (b + a) / b) by cfield_lra. rewrite e. cfield_lra.`, so that the
  side goals are the factors of `a` and `b` (2026-11-17).
- `field_lra` leaves a goal, or `assert ... by field_lra` says "Proof is not
  complete", when the nonzero facts it needs are not hypotheses as it wants
  them: `solve_nonzero` leaves `R1`, `1 + G x0`, `Rmax 1 y`; on `eps / 2 * m
  * / m = eps / 2` with `0 < m` in context; on a denominator `sin y * sin y`
  with only `0 < sin y * sin y`, since it wants each factor apart from zero.
  State the identity over variables, `forall k m : R, 0 < m -> k * m * / m =
  k`, and apply it; or name the product with `pose (c := ...)`, restate the
  goal over `c` and `clearbody c` first (2026-11-06).
- `ring_paths`, `field_paths` or `cfield_paths` not finishing (no error; the
  build times out). Large numerals: a proof that took under a second at `100`
  and `10` ran past 60 s at `1600` and `40`; keep numerals small and scale
  afterwards. Many denominators under `cfield_paths`, where `field` took a
  second: its cross-multiplied normal form grows with every distinct
  denominator and nested inverse (a derivative over `3`, `1 + t`, `1 - t` and
  `(1 + t) * (1 - t)`; an identity in `/ (2 * s + 1)` with `t * t * t` over `t
  * t`). Rewrite products of denominators into one form first, or prove the
  identity in steps, each `cfield_paths` over few denominators, joined by
  `cring_paths`. Find the call with truncated copies under `timeout`, not by
  rebuilding the file (2026-11-17). Many copies of one denominator also do
  it: an expanded inner product with twelve `1 / 2` factors
  (`Topology/Parallelogram`'s `midpoint_identity`) ran past 50 s even with
  its atoms generalized. State it over a variable `h` with `2 * h = 1`,
  prove `LHS = RHS + (2 * h - 1) * Q` by `cring_paths`, then `rewrite` the
  hypothesis and `cring_paths` again; apply that at `h := 1 / 2`
  (2026-11-17).
- A tactic that reifies a goal whose operation instances are still evars, as
  in a cast `(ltac:(cring_paths) : T)`, failing with "Unable to unify `R_inv
  n`" or leaving a `rewrite` with "Found no subterm matching": since an
  operation class is a function type, the unifier solved `?i` in `@inv A ?i
  y` by abstraction. Solve the evars by typeclass search first, as
  `cring_paths` now does (`cring_resolve`) (2026-11-16).
- A scratch copy killed with status 137 under `MemoryMax=2G` after a tactic
  change, when the file needs nearly that much unchanged (one `MDP/` file
  took 2.10 GB, and 2.16 GB with `cring_paths`). Measure the original's peak
  with `/usr/bin/time -f %M` under a 4G cap before calling a change a blowup
  (2026-11-16).
- A check `assert_succeeds tac`, or `tryif (tryif tac then fail else idtac)
  then fail else idtac`, keeping the goal closed when `tac` closes every
  goal: `then fail` runs `fail` on no goals, which succeeds. Use `gfail`,
  which fails with no goals (2026-11-16).
- A continuation passed to a recursive Ltac (`walk D k`, `k` a tactic name)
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
  names; do not add a Stdlib import back (2026-11-16).
- `q_field`'s side goal `Logic.not (Qeq q 0)` becomes `q <> 0` under `cfield_paths`:
  `exact (Q_pos_ne_zero _ hq)` replaces `intro h. exact (match Q_pos_ne_zero _ hq
  (Qeq_paths _ _ h) with end)`, and `Q_two_neq` replaces `Q_two_Qneq`. Several
  conditions come as one product: `split; apply Q_pos_ne_zero; assumption`
  (2026-11-16).
- `ltac:(cring_paths)` passed as a term under a binder, as in `Un_cv_ext u v
  (fun n => ltac:(cring_paths))` or `path_forall f g (fun x =>
  ltac:(cring_paths))`, failing with "The term "1" has type `cons (true, cons
  0%nat nil) nil = ...` while it is expected to have type `... cons 1%nat ...`":
  the goal it sees is `f x = g x` with `f` and `g` still lambdas, so the two
  sides' beta-redexes reify to different atoms. Write `ltac:(cbv beta;
  cring_paths)`, or cast the call to the reduced equation, `(ltac:(cring_paths)
  : c * f x = - c * - f x)` (2026-11-17).
- `cring_paths` failing with "No matching clauses for match" on a set
  membership such as `Build_HProp (0 * a = 0)`, which `ring_paths` closed:
  `cbn` first (2026-11-17).
- A file that wrote `List.nil` or `List.cons` for the hierarchy's lists
  failing with "The term `tr (Datatypes.nil; ...)`" after importing
  `CRingTactic`: the short name now finds Rocq's own list. Write
  `Hierarchy.List.nil` (2026-11-17).
- `cring_paths` over `poly K` ("The term "1" has type "?a = ?a" while it is
  expected to have type "IsCommutativeRing (Core.Trunc.Trunc 0
  (GraphQuotient ...))"") on a goal with a single atom: `f = f * 1 + 0`,
  `f = f * 1` and `f = f + 0` fail, while `f + f = f * 1 + f`, a goal with
  two atoms, and `a = 0 + a` over `K` succeed. Close such a goal with
  `monoid_unit_r` (`Algebra/PartialFractions`, 2026-11-17).
