# Pitfalls: ring_paths and field_paths

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

The tactics are `cring_paths`, `cfield_paths` and `cfield_lra`
(`Hierarchy/CRingTactic`, `Hierarchy/CFieldTactic`). They replaced
`ring_paths`, `field_paths`, `field_lra`, `q_ring` and `q_field`, over
Rocq Stdlib's `ring` and `field`, on 2026-11-17; an entry met before
then quotes the old error, "not a valid ring equation".

- `cring_paths` failing at `vm_compute` with two different atom lists,
  "The term "1" has type `Hierarchy.List.cons …` while it is expected to
  have type …" (formerly "not a valid ring equation"): the tactic reads
  atoms syntactically, so the two sides agree only up to conversion, or
  a side only reduces to a ring term. The causes met:
  - a `set` or `pose` name on one side and its body on the other: `by
    (unfold B; cring_paths)`; a hypothesis that a later `pose proof`
    brings in keeps the body, `fold s in e` leaves it unchanged without
    an error, and `change (body) with s in *` fails with "Cannot create
    self-referring hypothesis": `unfold s` before `cring_paths`, or
    `set` after the `pose proof` (2026-11-21);
  - `pow s 0` reduced by `cbn [pow]`, which also unfolds every `pow x 2`
    in the goal into products: `change (pow s 0) with 1` (2026-11-21);
  - a hidden type argument (`inr` at `Fin (nat_add l k)` against `Fin (l
    + k)`, or `Fin` unfolded to its `fix`), or a term kept after
    `generalize`;
  - a beta-redex `(fun n => ...) N` left by `rewrite Csum_S`: `cbn beta`
    first;
  - `ltac:(cring_paths)` as a term under a binder, as in `Un_cv_ext u v
    (fun n => ltac:(cring_paths))`, `path_forall`, `sum_eq`,
    `RiemannInt_ext` or `derivable_pt_lim_ext`, where the goal `f x = g
    x` keeps `f` and `g` as lambdas: write `ltac:(cbv beta;
    cring_paths)`, or cast it, `(ltac:(cring_paths) : c * f x = - c * -
    f x)`;
  - the `1` or `0` that `kronecker_refl` or `kronecker_inl_inr` leaves,
    which is `kronecker`'s generic ring unit and not `R`'s; a `0` went
    through, a `1` did not: rewrite it away by hand (`Rmult_1_r`) first
    (2026-11-21);
  - a side that only reduces to a ring term, which `cbn` and `unfold`
    do not expose: `sum_fin 0 _`, `scalar r x` at `Scalar R R`, a module
    operation on `fvec` as in `(y + scalar t (fbasis 1 i)) j`, the
    vector sums `cbn` leaves in `ffnet_eval`: `change` the goal to the
    written form (`0`, `r * x`, `y j + t * 1`); `pow x (S n)` for a
    variable `n`: `rewrite pow_S`; `1 * X.1 f` from a projection: `rewrite
    !Rmult_1_l`.

  Otherwise state the identity over plain variables, `assert (q : forall
  N S : R, N * (L * S * (b - a)) = N * (L * (b - a)) * S) by (intros;
  cring_paths)`, and close with `rewrite <- q` or `exact (q _ _)`,
  which unify up to conversion. `linarith` has the same trouble with two
  elaborations of one `sum_fin`; `refine (Rle_trans _ _ _ X _)` and a
  `change` to the `set` name help there (2026-11-17).
- `cring_paths` on an equation that needs `2 * / 2 = 1`, as `3 * e / 2 =
  e / 2 + e`: it is a field identity; use `cfield_paths` (2026-10-24).
- `cring_paths` failing after `rewrite <- (lemma : ... = 1)` or `rewrite
  <- (Rabs_pos_eq 2 _)`: the rewrite also changed other numerals and
  denominators. Use `refine (_ @ lemma)`, or assert the one equation
  wanted (2026-11-06).
- `cring_paths`, `rewrite` ("Found no subterm"), `refine`,
  `reflexivity`, `fsum_ext` ("Unable to unify"), on sums that print
  alike: `fsum` carries different `IsCommutativeMonoid` instance terms.
  Search over `R` gives `iscommutativemonoid_isabgroup` (`Reals/Axioms`'
  hint at priority 0), so a sum written over `R` meets `fsum_mult_l` and
  the other ring lemmas of `Combinatorics/FiniteSumRing` as one atom; a
  lemma over a module, such as `multilinear_expand` at `N := R`, carries
  `iscommutativemonoid_abgroup`. The instance is a proposition: match
  both `@fsum _ _ _ ?i _ _ _` and `destruct (path_ishprop i j)`. If
  convertible, `set (s := fsum x)` folds both, since `set` matches up to
  conversion, and `Rle_trans _ _ _ (Rle_of_eq _ _ (lemma …)) _` replaces
  `rewrite` (2026-11-06).
- `rewrite <- (fsum_zero (X := X))`, "Could not find an instance", `?H :
  Plus R`: the operations are unknown when search runs, so
  `Reals/Axioms`' hint does not match, even with `(A := R)`. Import
  `Probability/FiniteSpace`, whose `R_plus_commonoid` unifies with them,
  or `refine (transport (fun z => z ≤ _) (fsum_zero (A := R) (X := X))
  _)` (2026-11-06).
- `cfield_paths` or `cfield_lra` side goals: a discharger after the call
  failing, or "0 goals are focused". The nonzero conditions of the
  denominators come as one goal, a product of paths `x <> 0` in the
  tactic's own order, with numerals as written.
  - `repeat split; apply Rlt_neq; first [assumption | linarith]` closes
    the product whatever its order. A path hypothesis `h : x <> 0`
    closes its factor as it stands.
  - With `Reals/Positivity` imported, `repeat split; positivity` closes
    factors positive from hypotheses `0 < t`, and `Rlt_neq_neg` gives `x
    <> 0` from `x < 0`. It does not close `1 - 0 <> 0` (`apply Rlt_neq;
    refine (Rlt_rewrite_r _ Rlt_0_1); cring_paths` does), does not read
    `(0 < m)%nat` for `INR m` (`Rlt_neq _ (INR_pos m hm)`), knows `exp`
    only with `Analysis/PositivityFunctions` (`Rlt_neq _ (exp_pos _)`),
    and does not do arithmetic, as `1 - / 2 <> 0` or `x <> 0` from `0 <
    C` and `C < x`: `repeat split; first [positivity | apply Rlt_neq;
    assumption | apply Rlt_neq; linarith]`.
  - Numerals stay as written, so `4` is `1 + (1 + (1 + 1))` and `0 < 2 *
    2` does not prove it; `pose proof Rlt_0_1. repeat split; apply
    Rlt_neq; linarith.` covers numerals and sums such as `1 + 0`.
  - Over `Q`: `exact (Q_pos_ne_zero _ hq)` for `hq : 0 < q`, `Q_two_neq`
    for `2`, and `split; apply Q_pos_ne_zero; assumption` for a product.
  - A quotient by `1` or by a factor already proved, or a factor `1` in
    a product, leaves no side goal, so a discharger for it fails with "0
    goals are focused"; drop it.
  - A composite factor such as `1 + (1 - g) / (2 * g)` appears where
    `field` simplified it away. Rewrite it to one quotient first,
    `assert (e : 1 + a / b = (b + a) / b) by cfield_lra. rewrite e.`, so
    that the side goals are the factors of `a` and `b` (2026-11-21).
- `cring_paths` or `cfield_paths` not finishing (no error; the build
  times out):
  - large numerals: a proof that took under a second at `100` and `10`
    ran past 60 s at `1600` and `40`; keep numerals small and scale
    afterwards;
  - many distinct denominators or nested inverses under `cfield_paths`,
    whose cross-multiplied normal form grows with each: rewrite
    products of denominators into one form first, or prove the identity
    in steps over few denominators, joined by `cring_paths`;
  - many copies of one denominator (twelve `1 / 2` factors ran past 50
    s): state it over a variable `h` with `2 * h = 1`, prove `LHS = RHS
    + (2 * h - 1) * Q` by `cring_paths`, `rewrite` the hypothesis, and
    apply that at `h := 1 / 2`.
  - an identity that only moves a division, such as
    `a / (a + b) * c = a * c / (a + b)` with `b` holding inverses of
    its own: `cfield_paths` timed out, and `cring_paths` proves it at
    once, since `/ (a + b)` is an atom to it (2026-11-21).

  Find the call with truncated copies under `timeout`, not by
  rebuilding the file (2026-11-17).
- `rewrite (ltac:(unfold d; cring_paths) : ...)` for a `set` variable
  `d`, failing to typecheck: `assert (e : ...) by (unfold d;
  cring_paths). rewrite e.` closes it. (A cast whose operation instances
  were evars, "Unable to unify `R_inv n`", is solved by `cring_resolve`
  inside the tactic.) (2026-11-17)
- Status 137, a scratch copy killed under `MemoryMax=2G` after a change
  to a `cring_paths` call, when the file needs nearly that much
  unchanged (one took 2.10 GB, and 2.16 GB with `cring_paths`): measure
  the original's peak with `/usr/bin/time -f %M` under a 4G cap before
  calling a change a blowup (2026-11-16).
- `cring_paths` failing with "No matching clauses for match" on a set
  membership such as `Build_HProp (0 * a = 0)`: `cbn` first
  (2026-11-17).
- `cring_paths` over `poly K` failing on a goal with a single atom ("The
  term "1" has type "?a = ?a" while it is expected to have type
  "IsCommutativeRing (Core.Trunc.Trunc 0 (GraphQuotient ...))""): `f = f
  * 1 + 0`, `f = f * 1` and `f = f + 0` fail, while `f + f = f * 1 + f`
  succeeds. Close it with `monoid_unit_r` (2026-11-17).
- "The term `tr (Datatypes.nil; ...)`" in a file that wrote `List.nil`
  or `List.cons` for the hierarchy's lists, after importing
  `CRingTactic`: the short name finds Rocq's own list. Write
  `Hierarchy.List.nil` (2026-11-17).
- "The reference Logic.False was not found": a file had Rocq's `Logic`
  only through Stdlib imports, which the library no longer has. Write
  HoTT's `Empty`; do not import Stdlib (2026-11-16).

## Writing the tactics in Ltac

- `assert_succeeds tac`, or `tryif (tryif tac then fail else idtac) then
  fail else idtac`, keeping the goal closed when `tac` closes every
  goal: `then fail` runs `fail` on no goals, which succeeds. Use
  `gfail` (2026-11-16).
- A continuation passed to a recursive Ltac (`walk D k`, `k` a tactic
  name) running at once, on the original goal: an argument naming a
  tactic that begins with `match goal` is evaluated when passed. Call it
  by name at the base case (2026-11-16).
- `match goal with h : lt ?z ?t |- ?t <> ?z` missing `Rlt_0_2`: its type
  carries a cast `(2 : R)`, and Ltac's patterns compare syntactically.
  Use `refine (fun p => ne_of_lt z t _ p^); assumption`, which compares
  by conversion (2026-11-16).
