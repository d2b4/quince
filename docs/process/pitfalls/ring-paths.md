# Pitfalls: ring_paths and field_paths

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- 2026-11-07: `ring_paths`, "not a valid ring equation", when one side holds a `set`
  name (`B := eps / (Q + 1) * nV h`): ring takes it as an atom. `by (unfold B;
  ring_paths)` (`Differential/DifferentiableDependence`).
- 2026-11-07: `ring_paths`, "not a valid ring equation", on a regrouping of `of_nat n`,
  `L`, `b - a` and a `sup_norm … (x - y)` term, also after `generalize`: `assert (q :
  forall N S : R, N * (L * S * (b - a)) = N * (L * (b - a)) * S) by (intros; ring_paths)`
  and `rewrite <- q` (`Differential/PicardBounds`).
- `cring_paths` failing at `vm_compute` with two different atom lists: a
  term that one side hides as one atom. After `rewrite Csum_S` or `Csum_0`
  the summand is a beta-redex, `(fun n => ...) N`: `cbn beta` first. A
  `pose`d local is one atom and its body others: `unfold` the name first
  (2026-11-06).
- `ring_paths`, "not a valid ring equation", on a side that only reduces to
  a ring term: `sum_fin 0 _`, `scalar r x` at `Scalar R R`, a module
  operation on `fvec` as in `(y + scalar t (fbasis 1 i)) j`, the vector sums
  `cbn` leaves in `ffnet_eval`. `cbn` and `unfold scalar` do not help.
  `change` the goal to the written form (`0`, `r * x`, `y j + t * 1`). A
  `1 * X.1 f` from a projection such as `fst X.2 f g 1 1` wants `rewrite
  !Rmult_1_l`; `U i k` for `U` a `matrix (R := R)`, `linarith` (2026-11-05).
- `ring_paths`, "not a valid ring equation", when two factors are
  convertible but not syntactically equal: a hidden `inr` type argument `Fin
  (nat_add l k)` against `Fin (l + k)`, or a `set` variable against its
  body. State the regrouping as a lemma over variables, proved by
  `ring_paths`, and close with `exact (lemma _ _ _ _ _)`, which unifies up
  to conversion (2026-11-05).
- `ring_paths`, "not a valid ring equation", on `pow x (S n)` for a variable
  `n`: `rewrite pow_S` first. On an equation needing `2 * / 2 = 1`, as `3 *
  e / 2 = e / 2 + e`: `field_paths` (2026-10-24).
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
- `field_lra` by `assert ... by field_lra`, "Proof is not complete", on
  `eps / 2 * m * / m = eps / 2` with `0 < m` in context: state the identity
  over variables, `forall k m : R, 0 < m -> k * m * / m = k`, and apply it
  (2026-11-05).
- `field_paths` with two denominators leaves one goal `Logic.and (Logic.not (Req a 0)) (Logic.not (Req b 0))`, in an order of its own, and writes `4` as `Rmult (Rplus R1 R1) (Rplus R1 R1)`. Close it with `split; first [exact (Rlt_Req_neq' _ Rlt_0_2) | ...]`, and `4` with `Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2` (2026-11-06).
- `rewrite <- (lemma : ... = 1)`, or `<- (Rabs_pos_eq 2 _)`, also rewrites inside other numerals and denominators, and `ring_paths` then fails with "not a valid ring equation": use `refine (_ @ lemma)`, or assert the one equation you want (2026-11-06).
- `field_paths` side goals `Logic.not (Req x 0)` come in its own normal
  form, in any order inside nested `Logic.and`s: `R1` for `1`, `2` as `Rplus
  R1 R1`, `3` as `Rplus R1 (Rplus R1 R1)`, `2 * 3 * 4` as `2 * (2 * (2 *
  3))`. `solve_nonzero`, so `field_lra`, leaves them when the term is not a
  hypothesis's (`R1`, `1 + G x0`, `Rmax 1 y`). `linarith` does not read `R1`
  as `1`. Close with `apply Rlt_Req_neq'` and a positivity fact in that
  shape: `exact (ltac:(linarith) : 0 < 1 + G x0)`, `change (0 < (3 : R));
  linarith`, `exact (Rlt_Req_neq' _ Rlt_0_2)`; `R1 ≠ 0` is `Req_1_neq_0`,
  and a path `h : x <> 0` converts by `Reciprocal.neq_not_Req` (2026-11-05).
- `ring_paths` or `field_paths` not finishing within 60 s at numerals such
  as `1600` and `40`, in a proof that took under a second at `100` and `10`:
  keep numerals small and scale afterwards (2026-10-24).
- 2026-11-06: `field_lra` with a denominator `sin y * sin y` and only `0 < sin y * sin y` in
  context leaves a goal: it wants each factor apart from zero. Name the product with `pose (c
  := ...)`, restate the goal over `c`, and `clearbody c` first (`Fourier/Fejer`, `fejer`).
