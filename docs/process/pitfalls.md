# Pitfalls

Traps met while proving, grouped by tool. Each entry is one trap. It
starts with what a session would search for, the tactic or command and
the exact error text; then the fix; then one date, the last time the
trap was met. A file is named only when the fix depends on it. The
backlog keeps work, blocked items and decisions; a pitfall goes here
(owner decision, 2026-10-21). Remove an entry when the tool is fixed so
that the trap is gone.

**Search before adding.** Before writing an entry, search this file for
the tactic and for the error message. If an entry matches, extend it
and update its date instead of adding another. Each review consolidates
one section by these rules ([reviewing.md](reviewing.md)).

## linarith

- 2026-11-07: `linarith`, "no certificate", inside a `ltac:(...)` argument of
  `RiemannInt_le` whose function comes from `Riemann_integrable_minus`: the goal holds
  beta-redexes `(fun s => …) y`, and a `set` name (`G := integrand …`) in a hypothesis is
  another atom than its body in the goal. `cbn beta; unfold G in hb` first
  (`Differential/DependenceRemainder`).
- `linarith`, "no certificate", on a fact or goal that is an order fact only
  up to conversion. It does not read these as `<` or `≤`: `na : Rlt a 0` from a
  `destruct` on `a ≤ 0`, and a goal such as `lower cut_zero q`, take `change (a
  < 0) in na` or `change (q < 0)`; the beta-redex `pose proof t.2` gives for `t
  : Qpos` takes a cast, `pose proof (t.2 : 0 < t.1)`; `c.2 : 0 ≤ c.1` for `c :
  nonneg_real` goes in a term, `Rplus_le_0_compat _ _ c.2 IH` (2026-11-05).
- `linarith`, "no certificate", with one term spelled two ways. Atoms are
  compared up to beta and conversion only when their heads are the same, so
  these are two atoms each: a `set` variable and the term it names (a
  hypothesis proved or destructed after `set (y := e)` still names `e`, and
  `fold y in h` can miss it); one term with binder types `fp_outcome
  (sign_space n)` and `Fin n -> Bool`; `fun j : Fin n` and the `fun j : (fix
  Fin ...) n` that `cbn` leaves in a `dot` or `sum_fin` (`cring_paths` too).
  `set (x := ...) in *` after the `destruct`, then `change (... x ...) in h`
  on the other spelling, and `change` instead of `cbn` (2026-11-01).
- `linarith`, "no certificate", on an inverse: `/ (x * y)` is not `/ x * /
  y`, and `x * / x` is not `1`, since an inverse of a term with atoms is one
  atom. Products are distributed over sums. Give such facts as hypotheses,
  `field_paths` equations proved first (2026-10-22).
- `linarith`, "no certificate", on a function written inside `refine (tr
  (fun x => ...; ...))`: its `Plus`, `Mult` and `One` are shelved evars that
  print as the usual operations. `pose (h := (fun x => ...) : X -> R)`
  first, then `refine (tr (h; ...)); unfold h` (2026-10-24).
- `ltac:(linarith)` or any `ltac:(tac)` in a term, "no certificate", "Not
  convertible", "No matching clauses for match": `ltac:` runs before the
  term around it is unified, so its goal still has evars (`0 ≤ ?y`, `b <>
  ?j`) and may not see the surrounding hypotheses. Give the arguments,
  `assert` the fact first, cast the goal (`(ltac:(linarith) : 0 < 1 - v)`),
  or `apply lemma; [.. | linarith]` (2026-10-31).
- `linarith` running out of memory or timing out, status 137, in a proof
  with fifty or so order facts: it reads every hypothesis. Before the
  closing steps, `clear - h1 h2 ...` to the dozen needed; in a large context
  prefer `Rle_trans` chains to `ltac:(linarith)` (2026-10-30).
- `linarith` builds a term that `Qed` rejects, "Illegal application", after
  `generalize t h`: `h` stays in the context with `t` in its type. `revert
  h. generalize t.` instead (2026-10-22).
- 2026-11-06: `linarith` fails as `ltac:(linarith)` in an argument, as in `hz a (inl
  ltac:(linarith))`, where `assert (l : a ≤ - pi) by linarith` then `hz a (inl l)` succeeds
  in the same context (`Fourier/PeriodicExtend`). Assert the bound first.

## ring_paths and field_paths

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

## Notations

- `(... = npow (1 + Ci * z) n ...)%type` or `(A * C_cv (fun n => c + d n) c)%type`,
  "`c` has type `C` while it is expected to have type `Type`"; or the reverse,
  `*` or `+` between types read as the operations, "has type Type while it is
  expected to have type nat", "Could not find an instance ... `Mult Type`".
  Under `hierarchy_scope` or `nat_scope`, `*` in `{x : A & P * Q}` is
  multiplication and `+` in `(n = a) + (n = b)` is addition; `%type` turns
  them into types, but it reaches into `=` and into any argument with no scope
  of its own. Write `prod` and `sum`, which need no scope, when a factor's term
  contains `+` or `*`; or mark the term, `(1 + Ci * z)%hierarchy` (2026-11-06).
- `+` on `nat` reading as the sum of types, "has type nat while it is
  expected to have type Type", under `%type` or with no scope, as `{N' : nat
  & ((N' + n = N) * T)%type}` or `(b.1 + a.1)`: write `(N' + n)%nat`, or
  `prod (N' + n = N) T`. In a file importing only HoTT's `Basics` and
  `Types`, `+` is the sum type even under `%nat`, as in `Tm Sg (sig_bind c i
  + n)`: import `Spaces.Nat.Core`. (`Fin (k + m)` parses all the same,
  through `Fin`'s argument scope.) (2026-10-31).
- `(matrix_rank (fun u v => c * (q u * q v)) <= 1)%nat`, "c has type R while
  it is expected to have type nat": `%nat` reaches the real product. Write
  `leq (matrix_rank ...) 1` (2026-11-04).
- A numeral or operator at type `nat` or `Int` under `hierarchy_scope`:
  "Cannot infer the implicit parameter One of one whose type is `One nat`",
  "Could not find an instance ... `Plus nat`" or "`Inv nat`", "cannot unify
  trunc_index and nat", "has type trunc_index", or a numeral argument that does
  not reduce a `match` on `nat`. A numeral is the operation unless the argument
  carries `nat_scope`, `n / b` is the field's division, and with
  `Truncations.Core` imported a bare `0` or `n.+1` can read as a `trunc_index`.
  Write `1%nat`, `0%nat` or `O`, `(7%nat; isprime_7) : Prime`, `p <> 2%nat`,
  `legendre p 2%int`, `(n.+1 / b)%nat`, and `S n` in a hypothesis (2026-11-06).
- A numeral reading as `idpath`, or "a term of type `?a = ?a`" expected to
  be `R`. Numerals read in `hierarchy_scope`: `n` is the term `1 + (1 + ...
  1)` and `- n` is `neg n`, so `6` is not `2 * 3` up to syntax; relate them
  with `ring_paths`. Inside a `path_scope` notation such as `p @ q`, the
  operands of the operations and the arguments and casts of type `R`, `Q` or
  `C` read in `hierarchy_scope`, but a numeral that is a whole side of `=`,
  or cast to a variable carrier, reads as `idpath`: write `x = (1 : R)` or
  `(x = 1)%hierarchy`. `fun _ => 1` where the body's type is open
  (`fsum_ext`, `fprod_ext`) does the same: write `(fun _ : X => (1 : R))`
  (2026-10-28).
- An equation between numerals alone, with `Analysis/Complex` imported, as
  `assert (z : 2 * 1 = 2) by ring_paths`, can elaborate in `C` and fail to
  unify with the goal in `R`: cast one, `(2 : R) * 1 = 2` (2026-11-01).
- A variable named `o`, `oD` or `oR`, syntax errors "[open_binders] expected
  after 'fun'", "[simple_intropattern] expected after 'as'", "[name]
  expected after '('", "[term level 200] expected after '('": these are
  tokens of HoTT's composition notations. `oR` and others come from
  `Reserved Infix` in `HoTT/Basics/Notations.v`, so `Locate "oR"` finds
  nothing. An unexplained syntax error at a short name is this: rename it,
  as `odom`, `oDk` (2026-11-05).
- A section variable or binder named `S`, "Illegal application", "The term t
  has type nat while it is expected to have type Fin N", or a type error
  about the family: it hides the constructor `S` of `nat`, in `ap S e`, `tr
  (S n; u)` and `cube (S n)`. Name it otherwise, or write `n.+1`
  (2026-11-01).
- `[j]` or `[l, j]`, "Unknown interpretation for notation "[ _ ]"": the list
  notations are in `list_scope`. Add `Local Open Scope list_scope.`
  (2026-11-05).
- `rewrite` turning `a - b` into `a + - b`, or `x / y` into `x * / y`, changes
  nothing: each is notation for the other (2026-10-21).
- `@f n` with `Local Notation f := (M.f U0 El0)` reads `n` as the next
  explicit argument, though `f x xn ...` works applied. Write `@M.f _ U0 El0
  n` there (2026-10-29).
- `Local Notation W e := (M N1 I P S ob V (w e).1 (w e).2)`, "Illegal
  application": a notation must stand for one term, not the arguments of
  several lemmas, so this parses as `M` applied to the rest. Write them out
  (2026-10-28).
- `Local Notation` with the name of a constant the same file declares: this is
  not allowed; rename one (2026-10-29).
- `*)` in a header, as `[(ρ, *)]`, "Syntax error: illegal begin of vernac"
  at that line: it ends the comment wherever it appears. Write the point
  some other way (2026-10-29).
- `sum_fin_plus` or `sum_fin_ext` over a product on `Fin n`, a hang or a
  failed unification inside `zmod`: a product is `@sum_fin A mult one n f`,
  and unifying `?f k * ?g k` with a class unfolds the quotient. Give `A`,
  `mult`, `one` and both integrands (2026-10-22).
- `measurable_bot` or `measurable_join` with `Measure/Borel` imported are
  Borel's lemmas about the generated σ-algebra: write
  `SigmaAlgebra.measurable_join _ _ mU mV` and `@SigmaAlgebra.measurable_bot
  R _ _` (2026-10-24).
- A section `Local Notation` that is a `fun` gives lemmas whose result is a
  beta-redex, reported only as "Expected a single focused goal" after
  `integral_plus`: `pose proof` keeps the redex, instance search does not
  see through it, and the `IsIntegrable` arguments stay as goals. `cbn beta
  in ia, ib` (2026-11-05).
- `Search` and `About` print `HasTrChoice 0 nat` as `Projective.HasOChoice
  (Core.Tr 0) nat`, so a grep of their output for `HasTrChoice` calls the
  hypothesis unused: look for `HasOChoice`, and confirm by compiling a scratch
  copy without it (2026-11-06).

## Universes: diagnosis and sections

- `integral_reflect`, and so `integral_circle_reflect`, cannot have its two
  sides at one level: its printed constraints order position 4 of the two
  `integral@{...}` instances strictly (checked by a cycle search over `Print`
  output). So `v = - v` from a reflection fails with "has type T while expected
  T" when `v` is one integral, however the lemma is arranged, and
  `integrable_circle_reflect`'s binder and output differ likewise. Compute on the
  two halves instead, as `even_square_integral` does through `lebesgue_riemann`;
  to raise an `IsIntegrable` a level, reflect twice (`integrable_circle_lift`)
  (2026-11-06).
- A lemma with a `prod` of an integrable and an integral statement ties their
  levels together and clashes where either alone is fine: state two lemmas. Forcing
  one instance with `(mu := circle_measure)` hung the build at 300 s (2026-11-06).
- "Unable to unify" or "The term X has type T while it is expected to have
  type T", on two terms that print alike, with no "Universe inconsistency";
  "Could not find an instance" with the instance in context; "typing error
  while applying ring". The levels clash. Put the attempt in a scratch file
  with `Set Printing Universes`, `Print` the two lemmas, match the printed
  instances position by position and search the constraints after `|=` for a
  cycle. To find the culprit, abstract one argument at a time as a `fun`
  binder in a `pose proof`. Filter errors through a regex removing `@{...}`:
  they run to 60,000 characters. Keeping universes flexible with `Definition
  ... := ltac:(...)` did not help (2026-11-05).
- A hypothesis in a section `Context`, "Unable to unify" between terms that
  print alike, or "Cannot enforce Set = …": a `Context` fixes its universes
  rigidly for the whole section, as `hDa : IsHalfExtDeriv Vc a Da`, `ho :
  IsOrientedAtlas ...` or `IsCofArchimedean F` (every lemma of `Q`'s order then
  fails). Each lemma's constraints stay with it, so two lemmas can check and a
  third using both fail, with an inconsistency or a hang in instance search, and
  one `Qed` can break a later lemma. A statement that drops a section variable,
  as `{k & fcard S = 1 + k * p}` drops `P`, has its universes minimised against
  the rigid ones, so an instance declared in the section is not found. Take the
  hypothesis as an argument of each lemma, and state theorems after `End`. Give
  instances by name to see an inconsistency in place of a timeout (2026-11-05).
- A build that hangs on a `Definition` line, or `Check` taking 50 to 120 s
  or more, in a section over presheaves, sieves, `glue_ty w`,
  `psh_partial_ty`, `line_ty` or `ungl w`: their section `Context` variables
  are slow to elaborate, 0.02 to 0.5 s as binders of each declaration. Make
  `{Γ} {φ} {T}`, `w`, `K`, `E`, even `{Γ Δ : Psh}` binders of each
  declaration. If they must stay, declare `w` and every variable whose type
  mentions `glue_ty w` in one `Context` command. A statement naming a
  problem and its restriction can also fail with an inconsistency there
  (2026-10-30).
- `pose`, `assert`, or a lemma stated separately, then "Unable to unify", "l
  has type list@{u} ... expected list@{v}", or "universe inconsistency", where
  the same term given inline works: each fixes its levels where it is written,
  and a polymorphic statement's proof can order its universes but not equate
  them with each other or with `R`'s. So `pose (Q := fun i w n => ...)` beside a
  subcover from `IsCompact`, and a lemma `IsCompact (⊤ : box -> HProp)` beside
  `stone_weierstrass`, fail. Conversely a transport lemma stated by a local
  `assert` fails where a top-level lemma works. Try the other side of this before
  anything else. State constants generally (`c : ennreal`, not `inl c`) and give
  each instance as a term at its use (2026-11-04).
- `IsCompact`, "universe inconsistency: Cannot enforce X = R.u0", or "cannot
  ensure that Type@{..} is a subtype of Type@{..}": `IsCompact` quantifies
  over the cover's index type, so one hypothesis has one index universe, and
  `heine_borel_euclid` fixes it at `R`'s. A cover indexed by open sets of
  `M`, or by a type quantifying over `vec -> HProp`, is refused. Index by
  `nat` for a countable family, or by data (`vec * R`, or `R` naming a
  centre and radius) with `LEM (merely (BallData a d))` in the set, as
  `ball_set` and `compact_bound_local` do, or resize the sets with
  `lower_subset`. `Base.continuous_base` and `open_base_least` need the
  base's index in the subsets' universe, so for a base indexed by opens
  prove continuity point by point and close with
  `Interior.open_of_neighborhood` under `PropResizing` (2026-11-05).
- "Cannot enforce Set = …" in a class quantifying over rings, as `IsIntegers
  Z`: it fixes the ring's universe as one of its own, and `IsRing` is not
  cumulative with `Int`'s in `Set`. Mapping a model into `Int` and into
  itself needs `Z : Set`, a lemma argument and not a `Context` (2026-10-22).
- `rind_out`, "no subterm matching `rind@{_ Set}`", on a `~ (tau x <= n)`
  from `dec` or `gt_iff_not_leq`, which is `not@{Set}`: `stop_le` and
  `stop_gt` take propositions above `Set`. Decide the event, `dec (stop_le
  tau n x)` (2026-10-21).
- A section `Let` whose body mentions `lintegral` (about forty universe
  parameters), each lemma using it taking tens of seconds: use a `Local
  Notation` (2026-10-19).
- `Add Ring` or `Add Field` in a polymorphic section is refused, and
  Coq-HoTT's reflective `ring` ran out of memory on `1 * e + 0 = e`: such a
  section must be monomorphic, and its fixed universe reaches every type its
  lemmas are used at. `R` is a `Monomorphic Axiom` for this reason;
  `proofs.md` forbids new generic `Add Ring` sections (2026-10-21).
- `exact (p @ ap _ q @ r^)` over declarations with dozens of universe
  variables, failing on instances of `cpsh_mor` and `gp_t`: build it by
  `refine (p @ _)`, `refine (ap _ q @ _)`, `exact r^`. Likewise rewrite with
  `psh_pi_restr_value` before `apply elv_inj` (2026-10-29).

## Universes: measures and σ-algebras

- A change of variables over a binder `w` (`integral_translate`, `integral_dilate`, and so
  `integral_kernel_shift`) and dominated convergence on its other side, "The term X has type T
  while it is expected to have type T", at `IsMeasurableMap w`: the two want `w` measurable at
  levels that one `IsIntegrable lebesgue w` cannot give, however it is relevelled through
  `integrable_translate 0`. Take the integrand's measurability as a hypothesis of the
  dominated-convergence lemma and supply it from an integrability lemma for the changed integrand,
  as `bounded_near_cv` and `integrable_shift` do (2026-11-06).
- A lemma with `` `{HasTrChoice 0 nat} `` in the section `Context`, and a level such as
  `File.118` in a chain "Cannot enforce u = v because v < File.118 < u": the binder is rigid for the
  section. Give each lemma its own binder (2026-11-06).
- "Cannot infer the implicit parameter HasTrChoice0", with the one binder in the environment: pass
  `(HasTrChoice0 := choice_relevel (ch := HasTrChoice0))`. Where two uses still clash on one
  `integral`, prove a `Local` lemma with two binders and instantiate both with `choice_relevel`, as
  `Fourier/InversionAE`'s `fourier_inversion_aux`. `pose proof` shows the instance a `refine` hides
  (2026-11-06).
- A measurable-map fact on `R * R` built from `h` and a section integral of `h` through
  `lintegral_pushforward`, together in one proof, "Found no subterm matching lintegral" at
  `rewrite (lintegral_ext ...)`, or an `exact` that does not end: their levels of `h` differ. Take
  each fact as a hypothesis of a small lemma and pass `integrable_lift h IsIntegrable0` at each
  use, as `Fourier/GaussL1`'s `integrable_sheared_gen` does. `integrable_lift` dilates by `-1`
  twice; relevelling through `integrable_translate 0` did not help. The same file has
  `integral_relevel`, used with `^`, and `Un_cv_relevel` (2026-11-06).
- `integral_relevel` wants measurability strictly above both of its integrals, and `integrable_lift`
  only lowers, so relevelling an integral needs a hypothesis from higher up than the integrals
  around it. If two facts disagree only inside an integrand, do not relevel: leave the inner term
  abstract in the lemma (`S` in `Fourier/GaussL2`'s `pairing_cv`, `SR`, `SI` in
  `Fourier/PlancherelLimit`'s `plancherel_damped_abs`), so that the outer integral's levels do not
  meet the inner term's, and join two inner instances through a common form (two uses of
  `smooth_re_average`, one with `^`). `Fourier/GaussL2`'s `choice_lift` frees a `HasTrChoice` from
  the binder's level when `choice_relevel` is too tight (2026-11-06).
- To find the clash in "has type T while expected T": compile a truncated copy to a `pose proof` of
  the term, with `Set Printing Universes`, `Show` and `Show Universes`; merge the two statements'
  levels position by position, one pair at a time, over the printed constraints, until a strict
  cycle appears. The pair that closes it names the instance to leave abstract (2026-11-06).
- `integral`, `IsLp`, `IsMeasurableMap` have the level of sets at position 4. `integral_relevel`
  keeps it; `integral_dilate` raises it, so `integral_lower` (dilate at 1) hops it, twice when the
  order needs it. `integrable_lift` and `islp_cutoff` only lower it, and go below the `k` of
  `measurable_R` (its position 4) (2026-11-06).
- A closed `Local Lemma` that lowers an `IsLp` merged the levels of its two hypotheses, and the
  lowering could not then be used on a record's fields. The same term as a `Local Notation` kept
  them apart (`islp_lower` in `Fourier/PlancherelL2`). A level with only lower bounds is fixed at
  them when a definition closes, so a `ch : HasTrChoice 0 nat` passed on directly can be too low
  later: pass `choice_lift (ch := ch)`. In a statement, `let _ : HasTrChoice 0 nat := choice_lift
  (ch := ch) in` makes instance search take the lifted one (2026-11-06).
- Terms under `a.1` for `a` in a `Σ` type carry the levels of that type: destruct `a` first when a
  lemma's level clashes (2026-11-06).

- Two `integral (lebesgue_vec n)` that print alike, "Unable to unify", from
  `integral_diffeo` and `integral_lebesgue_vec_permute`: one has
  `integral`'s level below a level of `lebesgue_vec`, the other above. A map
  on `Fin n -> R` that a measure is pushed along goes through
  `measurable_vec_map_change`, or an invariance theorem relates two strictly
  ordered instances (`measurable_into_vec` puts its source above its
  target) (2026-11-05).
- `IsMeasurableMap` on `fvec n` rejected for "the same" instance, "Could not
  find an instance", "cannot unify is_measurable@{..}", `IsMeasure
  (lebesgue_vec n)` not found: pass every measurability of a map on `fvec n`
  as `fun B mB => measurable_vec_change n _ (m B mB)`, and every agreement
  of measures as `fun E mE => ... (measurable_vec_change n E mE)`. In a
  chain through `lintegral_agree`, `lintegral_with_density` on `det_measure`
  fails with a type that prints like the goal: state that step as a lemma of
  its own, and apply `SigmaFiniteUnique.restrict_unique` to the two measures
  first in the proof, composing the rest as one path; its `hgen` must come
  through closed boxes, `VecOpenSigma.generated_isopenvec`, since through
  Borel cylinders the π-λ step forbids it ("Cannot enforce u <= v")
  (2026-11-05).
- `IsSigmaAlgebra` is not cumulative. A σ-algebra eliminated into from a
  generated one has its values in exactly the universe that one quantifies
  over, and a measurable map into a generated σ-algebra forces its source
  below it. So one σ-algebra cannot be the target of both `vec_generated`
  and the Borel sets of `R` ("Could not find an instance for IsMeasure", or
  equal printed terms), and an induction on `n` through the product with `R`
  fails ("Cannot enforce u = v because v <= ... < u"). Resize the target
  with `DistSet.resize_hprop` under `ExcludedMiddle` and read it at two
  instances, as `measurable_vec` and `VecBoxUnique.generated_vec_box` do
  (2026-10-24).
- Induction on `n` with `lebesgue_vec n` in its hypothesis, through
  `lintegral_lebesgue_vec_S` or a lemma relating `n.+1` and `n`, "The term X
  has type T while it is expected to have type T": their `lebesgue_vec n`
  sits at instances the hypothesis cannot meet. Unfold `λⁿ⁺¹` as
  `lintegral_pushforward (H1 := measurable_prod) vec_snoc (prod_measure
  (lebesgue_vec n) lebesgue)`, rewrite the integrand in `fst p` and `snd p`,
  apply `tonelli_l`, and build the measurability from `measurable_fst`,
  `measurable_snd`, `measurable_compose` and `measurable_real_mult`, not
  through `vec_snoc`. Prove the successor case first (`2:{ … }`): the base
  case's lemmas fix the universes otherwise (2026-11-02).
- A map `y ↦ Π_{i<n} fᵢ(yᵢ)` or a sum of coordinates on `Fin n -> R`,
  measurable by induction through `vec_init`, through `measurable_real_plus`
  on `Fin n -> R`, or through the product σ-algebra on `(Fin n -> R) * R`:
  each fixes the vector σ-algebra apart from `lebesgue_vec`'s, and the last
  also fixes the Borel universe of its preimages to `R`'s. Use a product or
  sum over `Fin n` of maps on `R` composed with `measurable_vec_coord`, all
  over one source, as `measurable_prod_fin_real`, `measurable_sum_fin_real`
  and `measurable_linear_form` do (2026-11-05).
- `lintegral_pushforward` or `lintegral_scale` on the section measures `t ↦
  λⁿ(E_t)`, in a proof also using `lebesgue_vec_sections`: they are
  measurable (`measurable_section_measure_r`) only below the product's
  universe. Compute the sections pointwise (2026-10-24).
- `IsMeasurableMap` of a map `R → R`, "Cannot enforce u <= v because v < ...
  < u": build it where it is used, by `borel_continuous_R` (target a
  universe above source), not `measurable_real_continuous`, and not one
  hypothesis shared between an independence and an integrability. A
  hypothesis `IsMeasurableMap q` in an `assert` sets source and target
  equal, which no proof from `measurable_real_max` meets (2026-10-21).
- `f` and `f ∘ g` not addable in one `Lᵖ`, for `f`, `g` measurable by
  `borel_continuous_R`: the composite lands a universe up. For a
  homeomorphism such as `x ↦ x - t`, prove the Borel sets closed under it,
  pulling back each `M` in `borel`'s quantifier with `measurable_image g M`
  and checking the open sets, as `measurable_R_translate` does (2026-10-24).
- An induction applying its hypothesis to `h k ∘ g k`:
  `independent_seq_compose` moves independence a universe up. Fix the
  sequence and induct over the maps `h` (2026-10-21).
- `lindeberg_clt` or `lindeberg_clt_weak` refusing `forall m k,
  IsMeasurableMap (F m k)`, "Universe inconsistency", "Unable to satisfy ?H1
  (preimage ...) <= H1 (preimage ...)", when built by `measurable_real_mult`
  or `exact _`: `measurable_compose (f k) g` from the given `hm k` is
  accepted (2026-11-02).
- `continuous_mapping` on `w : weak_conv (fun n => law P (f n)) Q0` with
  `Q0` an arbitrary law, "The term w has type T while it is expected to have
  type T": explicit instances and eta do not help. Prove the step by
  `expectation_law` on each side; `continuous_mapping_rv`, with limit `law P
  f0`, is not affected (2026-11-01).
- `measurable_select`, "Unable to unify" on two `Build_HProp (... = d)`,
  with levels from `measurable_fin_argmax`: pass `measurable_iff _ _
  (measurable_fin_argmax ...) (fun x => (idmap, idmap))` (2026-11-04).
- `measurable_real_const` or `independent_product`, "universe inconsistency",
  on measurability for a generated σ-algebra `G` (`measurable_generated`)
  proved inside a proof, by `assert` or `set (G := ...)`, or at `X`'s
  σ-algebra in a section over `G`, where a fact derived through a map
  measurable for `G` puts the events of `R` above `G`'s universe. State it
  as lemmas of their own, prove the constant by `measurable_iff` with
  `measurable_top` and `measurable_bot`, and give the identity as
  `borel_continuous_R (fun y => y)` in a `simple refine` hole. In the section
  show a preimage is in `G` set by set, and take `X`-measurability as its own
  hypothesis; `exact _` there can give `IsMeasurableMap (fun x => Rmax 0 (r -
  emp x))` at the wrong universe, and `measurable_real_max _ _
  (IsMeasurableMap1 := measurable_real_plus _ _)` is accepted (2026-11-05).
- `cond_exp mu G sG sub` with `G` generated and shown inside `X`'s by
  `generated_least`, "Cannot enforce u = v": the `Lp` is at a lifted
  instance and `lp_class` of an `LpFun` on `X` does not typecheck. Abstract
  `G` in a section fails the same way once proofs fix it. For a statement
  about expectations on `X`, condition by hand on the sets of the generated
  σ-algebra, by independence (2026-10-31).
- `integral_agree`, "universe inconsistency" on `is_measurable`, on two laws
  proved equal with `measure_unique_pi`, which reads the generated σ-algebra
  a universe up: use `measure_unique_choice` under `HasTrChoice 0 nat`
  (2026-10-31).
- `freeze`, or a uniqueness through `prod_measure_unique`, "universe
  inconsistency", on a `Y` reached through a generated σ-algebra
  (`measurable_into_seq`, `measurable_pair`), which sits one universe above
  where the induction lands, or on a past `W` measured for a generated
  σ-algebra while `φ ∘ (W, f j)` is measured for `X`'s own. Run the
  uniqueness on the intersection of the two, `prod_measure_unique_sub` as in
  `Freezing.law_measurable`, and integrate with `fubini_l` only. Take
  integrability from an equal function measured another way, and to compare
  two integrals freeze their nonnegative difference and use
  `expectation_nonneg`, which needs no measurability (2026-10-23).
- `measurable_param_integral`, a measure used only to run Fubini, still sets
  universes: the law of a map from `X` as first factor ties that σ-algebra
  to `X`'s. The conclusion does not mention the measure, so pass a point
  mass, `pmeasure (dirac y0)`. Route composites through one shape, as a `g`
  on sequences composed from `X` and from a product set cannot be both
  (2026-10-23).
- A dilation of the `[0, ∞]` integral, "Could not find an instance for
  IsMeasurableMap fX", "Cannot enforce u <= v because v < u", or identical
  printed types later on: `∫ g(c x) dx = |c⁻¹| ∫ g` puts the left integral's
  σ-algebra strictly below the right's, and
  `IntegralDilate.lintegral_undilate`, `∫ g = |c| ∫ g(c x) dx`, is the form
  the density files accept. One `IsMeasurableMap fX` on `R` for both
  `lintegral_undilate` and Tonelli with `(v, w) ↦ fX (v * w)` closes a cycle,
  and so does a Borel `B` read through `measurable_snd`: take the composite
  measurable as its own hypothesis, read `B` through `x ↦ 1 * x`, and state
  the two steps as lemmas outside the section (2026-11-05).
- `quotient_density`'s law for the denominator refusing `gamma_law_div`'s
  law of `Y/c`, "Unable to unify" on `with_density` and `gamma_dens`, in
  every context tried: the clash is in the two lemmas' constraints. Rescale
  only the numerator, `(Y₁/m)/(Y₂/n) = (Y₁/(m/n))/Y₂`, which holds
  everywhere since `/0 = 0` (2026-11-04).
- `matrix_apply A x` has type `fvec n`, and a σ-algebra on `Fin n -> R` is
  not found for it: annotate `(fun x : Fin n -> R => (matrix_apply A x : Fin
  n -> R))` (2026-10-24).
- `measure_vec_unique` with `rho` left to search takes `rho := lebesgue_vec
  n`: pass it (2026-10-24).
- `measurable_compose f g` takes the measurability as implicit instances,
  not arguments; `pose proof` a non-instance such as `measurable_fst` first.
  Unifying `g o f` against a lambda can otherwise run to the memory cap
  (2026-10-24).

## Instance search: missing or wrong instances

- 2026-11-07: `modulehom_plus (A t) (hA t)` fails, "has type IsModuleHom (A t) while it
  is expected to have type V": the `IsModuleHom` argument of `modulehom_plus`,
  `modulehom_scalar`, `isgrouphom_modulehom` and `grouphom_inv` is implicit. For a
  section hypothesis `hA : forall t, IsModuleHom (A t)`, `pose proof (hA t)` first, then
  `rewrite (modulehom_plus (A t))` and `grouphom_inv (A t) z`
  (`Differential/VariationalEquation`).
- 2026-11-07: `IsNormed (fvec n) (inner_norm dot)` not found, reported as missing
  `Plus R`, `IsRing R`, `IsAbsValue Rabs` and the rest, even with `Topology/Hilbert` and
  `LinearAlgebra/EuclideanNorm` imported, while `isnormed_inner dot` typechecks. Declare
  `#[local] Instance isnormed_V : IsNormed V nV := isnormed_inner dot.` in the section
  (`Differential/PicardMap`).
- "Could not find an instance", "Cannot infer the implicit parameter", a leftover
  `IsHProp` goal or "2 goals are focused", when the instance's file is not imported.
  Coq-HoTT sets `Loose Hint Behavior "Strict"`: an instance or `::` field is used only
  in a file that imports, not merely requires, its file. The message does not name the
  module, and may name the first stuck argument, not the class that failed. When one
  instance of a term is missing, search leaves all its instance arguments unsolved and
  reports each, as a missing `Plus Int` beside a missing `Le Int`. `rocq_start` with a
  wider preamble hides it. After splitting a file, as a missing `Hom Type` or an unsolved
  `IsHProp (x ≤ y)`, a grep for the moved names misses the files using its instances and
  `#[export] Hint`s through search: build, and add the new file's import where the build
  names a missing instance. Known cases: `FiniteType.Finite (Fin n)` at `open_metric
  sup_dist` needs `Combinatorics/FiniteTypes`; `IsMeasurableMap (fun x => f x - g x)`
  needs `Measure/MeasurableReal`, or `Measure/IntegralTranslate` for `x ↦ x - t`;
  `IsMeasurableMap (fun x => of_real (g x))` needs `Measure/MeasurableExtended`; group
  lemmas at `R` or `Int` need `Monoid` (and `Ring` at `R`); `Le Int` is
  `Numbers/IntOrder`'s; `Example`s at `Type` needing `HasEquivs Type` need `WildUniverse`;
  `srapply Quotient_ind_hprop` on a polynomial, a second goal `forall x, IsHProp (...)`,
  needs `IsHSet R` through `Hierarchy/Monoid` (for `IsMonicDeg`, `unfold` it first and
  import `Types`, since search does not see through it to the product); `pcoeff P n` at
  `P : poly (R := C)`, "Cannot infer the implicit parameter H1 of pcoeff" (`Zero C`)
  while `eval P z` elaborates, needs `Hierarchy.Ring` for `IsRing C`, not only `Field`;
  `refine (issmoothon_fsum U oU _ _)`, "2 goals are focused", needs `Hierarchy.Monoid`
  and `Combinatorics` `FiniteType`, `FiniteTypes`, `FiniteClosure`. `Reals/Axioms` and
  `Numbers/RationalsOrderedField` export `R`'s and `Q`'s (2026-11-06).
- "Could not find an instance" for one declared local or as a `Definition`, the import
  being there: add `#[local] Existing Instance`, or pass it by name. `npow_mult_distrib`
  at `C`, `IsCommutativeMonoid mult 1`: `CRoot.C_mult_commonoid`, local to `CRoot` and
  `ComplexExp`. `sum_range_add` at `C`, no `IsSemiRing C`: `CPolySum.C_sum_shift` takes
  off the first term without it. `fold_range_add` over a product of reals, `Monoid.IsMonoid
  mult 1`: pass `(IsMonoid0 := R_mult_monoid)`. `IsSigmaAlgebra R`, after a lemma over the
  reals was generalised to `` `{IsSigmaAlgebra Z} ``: beside `#[local] Existing Instance
  measurable_R` a caller also needs `issigmaalgebra_R`. `sum_range_zeros` and the lemmas
  beside it over `IsOrderedField F`, a shelved `IsSemiRing F` goal or "Expected a single
  focused goal": `issemiring_isring` is a `Definition`, so add it as a local instance.
  `/ 1 = 1` is `DecField.decfield_inv_one`; `Rinv_1` does not exist (2026-11-06).
- "no type class instance found" or "Could not find an instance" with the instance in
  context or known, or `rewrite` saying "2 goals are focused": pass it by name.
  `HasTrChoice 0 nat` from `exact (independent_group_map ...)`: `refine` with `_` and
  close that goal with `exact HasTrChoice0`. `const_approximation` at `Cut`, no
  `IsPreMetric Cut`: `@const_approximation Cut _ ispremetric_cr a`. A section's
  `` `{!IsLp rho 2 g} `` with `rho` a local notation for `measure_plus mu nu`: bind it by
  name and pass `(IsLp1 := lg)` or `(IsIntegrable0 := i)`. `rewrite inner_norm_zero` on
  `inner_norm (V := fvec d) dot`, with `isinnerproduct_dot` local: `rewrite
  (inner_norm_zero dot)` (2026-11-04).
- `exact _`, or a class field with its structure left to search, silently taking the
  first instance found: a section's hypothesis, or anything matching an unknown argument.
  An instance with no premises, or premises of its own class, matches every such goal.
  `exact _` for `IsHSet` using `setalg_hprop` of `IsSetAlgebra` makes the lemma take that
  class as an argument: `About` shows it, and the lemma goes in a section without the
  class. `measure_nonneg _ mU`: declare constructions like a sum or zero measure as
  definitions, or give `(mu := P)` (2026-10-24).
- `update U k V` at a constant family has type `forall j, (fun _ => R) j`,
  "Could not find an instance for "Measurable (forall j : nat, (fun _ : nat
  => R) j)"", and `apply update_other` fails to unify. Cast `(update (fst p)
  k (snd p) : nat -> R)`, and give the family, `apply (update_other (fun _
  => R))` (2026-10-31).
- `rewrite multilinear_plus` or `multilinear_scalar`, no subterm `a (update
  _ _ (_ + _))`: the goal's `+` on `V` is the section's and the lemma's the
  family's at `i`. Write `pose proof (@multilinear_plus R k (fun _ => V) _ _
  R _ _ a _ v i y z)` and rewrite with it (2026-11-05).
- `refine (rank_sum_le _ (fun j u v => kronecker k (b j) i * …) _)`, then
  `cring_paths` failing about unequal lists: `kronecker`'s `Zero` and `One`
  stay evars. `pose` the matrix first, with `kronecker (R := R)`
  (2026-11-04).
- A `Plus Qpos` instance made `+` between `Q` terms elaborate at `Qpos`:
  `Qpos` has no operation instances, and its sum is `qpos_plus`
  (2026-10-22).
- `` `{Recip A} `` adding two hidden arguments: a class binder whose class
  has class parameters generalizes fresh copies. Write `` `{!Recip A} ``
  (2026-10-21).
- A `#[local] Instance : IsTopology space := istopology_sub A` has `open_sub
  A` as its `Open`, so terms mix it with the global one and print alike.
  State it as `@IsTopology space (open_boundary_space Uc phi)` (2026-11-05).
- `generated_rec`, or a lemma over a group action at `subgroup_act Q act`,
  leaves `IsGroup ?op ?e ?inv` as goals: name them, `(op := plus) (e :=
  zero) (inv := neg)`, or `(op := subgroup_mul Q) (e := subgroup_one Q) (inv
  := subgroup_neg Q)` in a `pose proof` (2026-10-22).
- `ismodulehom_qm_rec` not typing at an algebra's structure: a quotient of
  an algebra by an ideal has two non-convertible module structures,
  `plus_qm`, `scalar_qm` and `plus_qr`, `scalar_qa`. Prove the instance by
  `Quotient_ind_hprop`, or use `ismodulehom_qr_rec` for a ring homomorphism
  (2026-10-21).
- `filter_meet _ _` or `filter_imply` with a hypothesis of type
  `filter_image f F P`, a long `Unable to unify`: the image filter is taken
  as the class's `F`. Write `@filter_meet _ F _ P Q a b` (2026-10-24).
- `IsContinuous g` has no `IsHProp` by itself, so `Trunc_rec` cannot reach
  it and `strip_truncations` says "Failed to progress". In a metric space,
  `rewrite (open_metric_at d U); exact _` proves `IsHProp (is_open U)`, then
  `unfold IsContinuous; exact _`; `ContinuousMap.ishprop_iscontinuous` needs
  `IsTopology` instances (2026-11-01).
- `chart_open_image (IsChart := atlas_chart j) _ cl`, "Cannot infer the
  implicit parameter IsSmoothAtlas of atlas_chart": the `_` is solved only
  by unfolding `closed`, after search has run. Give `(complement K)`
  (2026-11-05).
- `Build_IsGroupHom _ _ _ _ g (fun _ _ => idpath)` or
  `GroupExact.isgrouphom_grp_cxfib` inline in an `AbGroupIso`, "cannot
  satisfy constraint" on `subgroup_mul` or `fst (abgroup_op P a a0).1`, or a
  state out of memory: state an instance proved by `constructor; intros x y;
  reflexivity`, or `apply path_sigma_hprop`, and name it (2026-10-22).

- "Could not find an instance for `IsMonoid plus (scalar t h)`" (or `(- (L h * t))`) from
  `rewrite monoid_unit_r` or `rewrite (monoid_unit_r y)` in a normed space `E`: the pattern
  `_ + ?unit` unifies with the first sum it meets, in `R` or in `E`, fixing the unit to that
  sum's right side before search runs. Rewrite with a named path instead, `assert (y0 : y + 0 =
  y) by exact (monoid_unit_r y)`, as `Differential/Gateaux` does (2026-11-07).

## Instance search: searches that do not end

- `exact _` for `IsMeasurableMap` past every timeout or out of memory: the search does not
  fail. Met on `/ e w` (no instance covers the reciprocal), `f x * pow (f x) n`, `Rmax (ln c)
  (...)`, a map after `destruct (dec (i = j))`, and a hole of `refine (_, _, _)`. Name the
  pieces: `measurable_real_plus`, `_mult`, `_const`, `_opp`, `_max`,
  `Measure/MeasurableInverse.measurable_real_inv`, after `pose proof` of each factor, with
  `(IsMeasurableMap0 := m1) (IsMeasurableMap1 := m2)`; on a nested product, give every
  instance, and for section variables every implicit argument by name (2026-11-04).
- `rewrite (expectation_scal P c f)` to the timeout, with only `IsIntegrable (pmeasure P) f'`
  and `f'` equal to `f` by unfolding a `pose`: the same search, unfolding without end. Assert
  it first, `assert (IsMeasurableMap f) by (unfold G; exact _)` (2026-11-01).
- A lemma with limit `dprob (normal_density 0 1 Rlt_0_1)` and an `IsProbabilityMeasure Q0`
  argument (`weak_conv_of_close`) past every timeout: the search for `IsMeasurableMap (dens
  ...)` never fails. Add `#[local] Existing Instance measurable_std_normal_density.`
  (2026-11-02).
- `integrable_finite _ _ I` past every timeout, or `ismodulehom_qr_rec _ _ _` against a
  recursor defined as `qr_rec` for minutes: a lemma with `_` for its parameters. Give them,
  `@integrable_finite _ _ _ _ _ _ I`, or the ideal, the map and the vanishing proof. A
  placeholder for a proof that cannot exist, as a bound `0` with `_`, runs to the memory cap
  (2026-10-24).
- `Proof. unfold IsOrientationPreserving. exact _. Qed.` never returning: do not state an
  `IsHProp` by search for `forall i j y, read_dom ... i j y -> 0 < det (read_jacobian ...)`
  (2026-11-05).
- A record of two equations at `prod A B`'s ring structure given as `{| f := path_prod' ...
  |}`, killed at 120 s: `constructor; apply path_prod; cbn`, then one `exact` per component.
  When a compile hangs, try this before suspecting looping instances (2026-10-22).
- `Command got signal KILL` after adding `#[local] Existing Instance` of a definition `Open
  (M * R)` that takes `Open M`: a goal `Open ?X` unifies `?X` with `?M * R` and asks `Open ?M`
  without end. Keep it a definition, and in a section with `M` fixed add `#[local] Hint Extern
  0 (Open (M * R)) => exact open_mcyl : typeclass_instances.` (2026-11-05).
- `rewrite (modulehom_minus C x y)`, or `bl_le nE nF (C - D) v` checked against
  `nF (C v - D v) ≤ ...`, killed at the 2 G cap: `C` a bound variable whose
  `IsBoundedLinear` sits inside a hypothesis (`hC : IsInverseOp nE nF C B'`), so the search
  for `IsModuleHom C` does not end; and the operator `C - D` of `L(E, F)` does not convert
  to the pointwise difference in reasonable time. Put the instance in context first, `pose
  proof (fst (fst hC)) as iC`, and use `BoundedLinearComplete.bl_diff_le`, stated
  pointwise (2026-11-07).
- `IsComplete (norm_dist (prod_norm nE nF))`, or `is_lim_sequence_metric_iff (norm_dist nE)`,
  killed at the memory cap with `IsBanach E nE` and `IsBanach F nF` in context: the search
  for `IsMetric (norm_dist _)` leaves `ismetric_norm_dist`'s scalar ring open and does not
  end. Give the absolute value, `#[local] Instance : IsMetric (norm_dist (prod_norm nE nF))
  := ismetric_norm_dist Rabs (prod_norm nE nF)`, or pass `(ismetric_norm_dist Rabs nE)`
  with `@` (`Functional/ProductBanach`, 2026-11-07).
- `rewrite !(abgroup_minus_interchange ...)` runs without end: each rewrite makes a new
  `(a + b) - (c + d)`. Give the four arguments and rewrite once (2026-11-07).

## Wild categories

- `Hom` is a definitional class (`Hom A` is `A -> A -> Type`), so unification
  solves a hidden `Hom` with any function of the right type: a defined `GpdHom
  f g := hom f g` becomes the hom-type's own graph, `@Hom_path (hom a b) _ _ f
  g` elaborates at `fun _ _ => A`, and `(t : cat_comp f g $== h)` elaborates as
  a 1-cell hom, since `$==` is notation for `hom` at any level. Write 2-cells
  with `$==` and the type argument `_`, or in full, `@hom (@hom A _ a b)
  (is2graph_hom a b) f g`; after writing such a class, `Set Printing All` and
  look for a constant function as a `Hom` (2026-10-22).
- `DHom p f' g'` or `DId x.2` failing far from the cause: `DHom` is a
  definitional class solved from the wrong argument. Write `DHom (D := fun k
  : hom a b => DHom k a' b') p f' g'`, build pairs of the total category
  with `exist`, and build composites of displayed 2-cells from the last
  factor back (2026-10-22).
- Over `wild_op A`, `Is2Graph`, `CatId`, `Is1Cat`, `HasEquivs`, or `Hom
  (wild_op A)` not found, or over 120 s: pass by name, `@opyoneda_isinj
  (wild_op A) _ (is2graph_op (A := A)) (catid_op (A := A)) ...`, give
  `NatEquiv`'s instances and build with `snapply Build_NatEquiv` in a proof.
  Give `(x := x)` and a lemma's objects; leave a `Definition` mentioning
  `wild_op (wild_op A)` and `A` untyped; write `gpd_comp (A := F a) p q` for
  `p $@ q` in a 0-groupoid; pass `isnat`'s instance. `wild_op (wild_op A)` has
  `A`'s `Is1Cat` up to conversion but not its `HasEquivs`: rebuild natural
  equivalences with `Build_NatEquiv'` (2026-10-22).
- `pose (p := (t : T))` hanging, on a 2-cell of `wild_op A` cast inline: `pose
  (p := t)`, then a second `pose` casting `p`. Likewise an equivalence named
  at `A`'s `CatEquiv` (2026-10-22).
- `cat_comp (wild_associator a b c) f` in a class field, instances unsolved:
  write `cate_fun` out (2026-10-22).
- A definition standing for a hom-type, `elt P B := hom P B`, hides it from
  search in later statements: make it a notation (2026-10-22).
- An `Example` about `cat_pb_pr1` over `Type`, over 2 GB and killed: name
  the `CatPullback` and `IsHSet` instances (2026-10-22).
- `refine` with holes at each position in a long composite, inside `first`,
  timing out: a failed attempt unfolds `cate_fun`, and a postponed
  constraint escapes `first` without `solve_constraints`. Match the
  composite in Ltac and give the law's arguments, as
  `WildBinProductsMonoidal`'s `redex` does (2026-10-22).
- A field projection with one explicit argument too many, as `cmo_comm F I`,
  hanging instead of failing: under `Timeout`, `Check` reports the illegal
  application; read a law's arguments with `About` (2026-10-22).
- `fmap_tensor_assoc x x x`, failing on `p` against `tensorA (fst p) (snd
  p)`: pass `(F := G)`, and run `cbn [fst snd]` after `fmap_tensor_nat_l`
  and `_r` (2026-10-22).
- `pointed_reduce` and `pelim` leaving base-point paths, on `X $-> Y` or `f
  $== g` in `pType`: state them as `X ->* Y`, `f ==* g`, `o*` (2026-10-23).
- `cat_comp` over a `PreCategory`: "Unable to unify cat_compm C ..." on
  `cat_comp (fst f) h` in `prod_precategory (opposite C) C`, where it takes the
  opposite's `CatComp`, and "Wrong argument name C" on `cat_comp (C :=
  hset_precategory) f g`, since it is a Hierarchy operation over `CatComp`.
  Write `@cat_comp C (cat_hom C) (cat_compm C) a b c f g`, or `@cat_comp
  hset_precategory _ _ A B Z f g`, and prove each law over `C`, applied by
  `exact` (2026-10-30).

## rocq-mcp

- `rocq_start` succeeding but a name unbound, "The reference ... was not
  found", or `Locate` finding nothing. Four causes: the preamble swallows
  errors, so an import naming a module not in that directory drops that
  line's names, and "Compiled library ... makes inconsistent assumptions"
  shows only when `rocq_check` runs the last `Require` line; a preamble
  state is cached by the preamble's text, so it misses a lemma rebuilt
  since; a running server does not see a new directory; and a
  file-and-position start, even with `force_restart`, may miss an import
  just added. `dune build` every module imported, start again with
  `force_restart`, and where the state still lags, test the step by
  editing and building with dune (2026-11-05).
- `rocq_start` by theorem name on a lemma using `Context` variables, "The
  reference th0 was not found", or no goals by position: start from a
  preamble with the variables as explicit arguments (2026-11-02).
- A `Definition` in `rocq_start`'s preamble is not in the returned state:
  put only imports, scopes, `Section` and `Context` there, and run
  definitions with `rocq_check` (2026-11-01).
- `rocq_start` on a file timing out, `memory_exhausted` or "Stack
  overflow": it checks the whole file, so a slow or broken proof anywhere
  in it, or an `Example ... := idpath` on numbers near `16⁸` in unary
  `nat`, stops it. Start from a preamble with the file's text up to the
  target. The server refuses paths outside the repository; a scratch copy
  goes in `_scratch/`, which dune skips, and is deleted before committing
  (2026-10-31).
- `memory_exhausted`, or a compile over 4 GB, on a `Drel` built by
  `drel_and` from `Defined` parts against a named `Definition` of the
  relation: `Qed` parts, an unfolded statement and `drel_equiv` with an
  `idmap` iff took 2 GB. Files over `DioMeet` and `DioCipher` take about
  2 GB, so a 2 GB cap kills them (2026-10-31).
- `rocq_query` with several commands returning only one error: it stops at
  the first that fails. Query unsure names in a call of their own; and
  where `About` prints hundreds of universe names (25,000 characters for
  `pairs_pos`, which the rocq-search skill's 40-line cut leaves alone),
  use `Check`, or read the `Context` and the variables the lemma uses
  (2026-10-31).
- `rocq_step_multi` or `rocq_check` output of tens of thousands of tokens:
  `rocq_step_multi` prints all goals with the whole context per success,
  and each `rocq_check` success prints every command since `rocq_start`.
  Try candidates one at a time with `rocq_check`, as
  `first [ tac | fail 0 "tag" ]`, and after a dozen definitions write them
  to a copy and start from its end (2026-10-29).
- A `last_valid_state_id` after a failed `rocq_check` may sit inside a `{`
  the body opened: restart from the state before the body (2026-10-21).

## Builds and make verify

- A comment edit still rebuilds every dependent: after touching a widely imported file such as
  `Optimization/GradientDescent`, `dune build` took over 570 s and `verify.py` another 504 s. Run
  them as two separate commands, each within the 600 s tool limit (2026-11-08).
- `Error: Unknown option -arg` from `rocq compile` on a scratch file: `_CoqProject`'s `-arg`
  lines are not `rocq compile` options. Pass `-R <repository>/_build/default/theories Quince
  -noinit -indices-matter`, without `-arg` (2026-11-06).
- A build that prints nothing: `timeout 170 ... dune build ... > log 2>&1` is silent on
  success and on a hang. Print the status with `; echo "exit $?"` (2026-11-05).
- "Command got signal KILL" on `theories/dune` (or `audit/dune`) has four causes.
  - From `dune build theories/<Dir>/<File>.vo` on a new file whose dependencies are built:
    a hang in that file, stopped by the memory cap. Do not rerun it; compile truncated
    copies under `systemd-run ... MemoryMax=2G` to find the sentence, or step to it with
    `rocq_start` from a preamble. The cause is usually a search that does not end (see
    "Instance search: searches that do not end") (2026-11-07).
  - From `scripts/verify.py`, with exit 124 twice and no compile error, after a change to
    a low file (`Reals/`, `Hierarchy/`, `Categories/BinProduct`, `Topology/Base`): the
    rebuild of most of the library is only slow, over 25 minutes in the worst case, and dune
    keeps what it built. Before calling a second timeout a hang, run `timeout 540 opam exec
    --switch=. -- dune build -j8` until it prints nothing, then `verify.py` (2026-11-06).
  - In a capped session, with the rocq server's `pet` grown (2 GB after a few `rocq_start`s
    on `MDP` files): it counts against the cap. Stop this session's `pet` by its PID before
    `make verify`; the server starts a new one. If an audit part grows past the cap, raise
    `SHARDS` in `scripts/check_assumptions.py` and name the new files in `audit/dune`
    (2026-10-30).
  - From `scripts/verify.py` in a session capped at 6 GB, after edits to the comments of
    several files with many dependents: eight workers rebuild those dependents at once, and
    `memory.events` under the session's cgroup shows `oom_kill`. Run `timeout 570 opam exec
    --switch=. -- dune build -j3`, then `verify.py`, which then has nothing to rebuild
    (2026-11-08).
- "Another Dune instance is currently running", after `timeout` around `scripts/verify.py`,
  which killed the script and left its dune running. The script bounds itself: stop that
  dune by its PID, then run it alone with the Bash tool's timeout at 10 minutes
  (2026-11-05).
- `_build/default/audit/Assumptions.out` with an old mtime after a change: dune's shared
  cache hard-links an identical output. Ask `dune build -j1 audit/Assumptions.out`, not the
  mtime; a `make verify` of about 10 s after a full build has run the audit (2026-10-30).
- An outer `timeout` shorter than `scripts/verify.py`'s own bound kills the script but leaves its `make verify` and `dune build` running, and the next run stops with "Another Dune instance is currently running": a full rebuild after a comment edit takes about 520 s, so give it `timeout 590`, and if one was orphaned stop only those two PIDs (2026-11-08).

## Other tactics: truncations, destruct and induction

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
  goal has no `IsHProp` instance: `IsMultilinear f * IsAlternating f` is a
  record, so prove the proposition first, as
  `ManifoldExtDeriv.ishprop_form_at` does. The hypothesis is a `pose`d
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

## Other tactics: cbn, rewrite, change and apply

- `apply path_cmap` on `CMap (sub_dist Rdist (closed_interval a b)) nV`, then "2 goals are focused": `apply` leaves the instance `IsMetric dI` as a goal. Write `apply path_cmap; [exact _ | ]` (2026-11-07).
- `exact (path_sigma_hprop _ _ h)` for `F p = p` on a ball `cball nC c r`, "`h` has type `K x = x` while it is expected to have type `?u.1 = ?v.1`": the unifier does not reduce `(F p).1`. `apply path_sigma_hprop. exact h.` works (2026-11-07).
- `rewrite !Rabs_mult` on a product with `gauss_kernel e x`, then "Found no subterm matching
  Rabs (gauss_kernel e ?x)": the repeat matched `gauss_kernel`, a product by its definition, and
  unfolded it. Rewrite with `(Rabs_mult (w s))`, naming the left factor (2026-11-06).
- `ring_paths`, "not a valid ring equation", after `cbn` on a goal with `INR (S k)` on one side only: `cbn` turns it to `1 + INR k` wherever it can, and `sum_range f (S n)` stays folded under `cbn [sum_range]`. Use `cbn [fst snd]` to reduce a code, and `unfold sum_range. cbn.` to expand the sum (2026-11-06).
- `rewrite`, "Found no subterm matching", after `cbn` on `C_norm_sq (Build_C x y)`: `cbn` leaves `C_norm_sq` folded. `unfold C_norm_sq. cbn.` gives `x * x + y * y` (2026-11-05).
- `rewrite !Cmod_mult` running one step too far on `Cmod (npow w (S n))`, since `npow w (S n)` reduces to a product: count the rewrites, `rewrite Cmod_mult, Cmod_mult` (2026-11-05).
- `cbn` unfolding more than the goal needs; then `rewrite`, "Found no
  subterm matching", `ring_paths`, or a lemma fails on what it left. Cases:
  `n + m` to `nat_iter n S m`; `cat_comp` to `catcomp_hset ...` on
  `cart_cube`; a `DecidablePaths (Fin k.+1)` in `update` to a `fix`;
  `nat_split`, `nat_double` of a symbolic code to nested matches; a
  composite of equivalences into a classifying space (past 4 GB). Leave
  `cbn` out and `change` to the written form, restrict it (`cbn [tdec]`,
  `cbn beta`), or state the unfolding once as an `Example ... := idpath`
  lemma and rewrite (2026-11-05).
- `apply`, an order lemma against `≤` on `R` or `derivable_pt_lim`: a
  page-long universe dump or failure to unify two `Trunc (-1)` bodies, as
  `apply` unfolds `≤` to its or-definition. Use `refine`: `refine
  (expectation_mono P _ _ _)`, `refine (derivable_pt_lim_scal _ _ 0 _ _)`,
  `refine (derivable_pt_lim_sum_fin n (fun j t => _) _ 0 _)` (2026-11-05).
- `rewrite lemma` with no arguments taking the wrong match: the first `exp
  (- ?x)`, the first power in `rewrite INR_nat_pow`, `length (?P ++ ?Q)`
  inside a `set` definition's body, a summand that unfolds to a sum for
  `sum_fin_plus`; and a later rewrite finds nothing. Give the arguments,
  `exp_Ropp (ln t)`, `(INR_nat_pow 2)`, `(sum_fin_plus _ (fun i => D * E
  i))` (2026-11-05).
- `rewrite <- exp_0` rewrites every `1`, inside the numeral `2` as well. And
  `rewrite (e : (2 : R) = 1 + 1)`, "subgoal identical to the original goal":
  `2` already is `1 + 1`. Assert the fact and `rewrite ... in` it
  (2026-11-01).
- `rewrite` hanging or out of memory: `rewrite !(Rmax_comm _ 1)` tries each
  match, unfolding `dec_max`; a pattern such as `kronecker (R := P) _ _ _`
  in a determinant of polynomials unfolds the Leibniz sum. Name the
  arguments, or rewrite under an explicit `ap`. A `Scalar` there may pick
  the polynomials' action: write `scalar (kronecker (R := R) n i l)`
  (2026-10-22).
- `rewrite (_ : P) by tac`, "Cannot infer this placeholder": `assert (E : P)
  by tac; rewrite E; clear E`. `nat_norm` reads a `set` variable as an atom,
  so `unfold` it first (2026-10-31).
- `rewrite update_update in h1` leaving a second goal `Funext`: name the
  arguments (2026-10-31).
- `change (U x) in h`, `Not a type`, with `U : X -> HProp`: use `transport
  (fun u => U u) e h` or `Trunc_rec` (2026-11-05).
- `change (sum_range f (S (S m))) with (...)` on `sum_range f (S m + 1)`
  running and changing nothing, as `S m + 1` is not convertible to `S (S
  m)`: `nat_add` recurses on its first argument. Rewrite `nat_add_comm (S m)
  1`, unfold with `assert (sp : ... = ...) by reflexivity`, and `rewrite
  sp`. A depth `S e + d` needs `change` to `S (e + d)` (2026-11-01).
- `repeat apply Rmult_le_pos` on `0 ≤ x * g`, `g` a `set` variable: it
  unfolds and splits `g`. Give the product's proof term (2026-10-24).
- `refine (lemma _ _ a idpath)` for a transport lemma whose path is a large
  term (from `path_codepsh`, `path_nattrans`), failing to unify: take it
  from the goal, `match goal with |- (transport _ ?p ?N).1 a = _ => exact
  (lemma p N a idpath) end` (2026-10-21).
- `transport` with motive `(fun w => _ ≤ w)`, a stack overflow from
  unfolding `ip_norm`: give the left side, or the path's type (2026-10-22).
- `transitivity a b` for `≤` in `[0, ∞]`, "Unable to satisfy the following
  constraints" over an unfolded `match`, and `apply (antisymmetry (≤))`,
  "Unable to unify Type with Prop": Stdlib's `Setoid` shadows HoTT's
  `transitivity`, `irreflexivity` and `antisymmetry`. Drop the import when
  nothing needs it (`linarith` does not), or write `Overture.transitivity`,
  `pseudo_order_antisym _ _ (r, r)` (2026-11-02).
- `Overture.transitivity` in `[0, ∞]`, "Could not find an instance for
  Overture.Transitive le": import `Hierarchy/Orders` (2026-11-02).
- `irreflexivity lt b' r'`, "of type Empty cannot be applied", after imports
  changed: a kernel module loading Coq-HoTT's `Classes` changes `Arguments`
  in every importer. Write `irreflexivity (R := lt) x`, and expect such
  differences when switching a file off such a module (2026-10-23).
- `snrapply` warns as deprecated: write `snapply` (2026-10-29).
- `Example ... := idpath` failing or exponential. A component of a lemma's
  result needs the lemma closed with `Defined`. A `Fixpoint` naming its
  recursive call more than once unfolds each copy: pass the call once to a
  helper. A `pb_lift` over `hset_pullbacks` or `bp_pair (binproducts_hset A
  B) f g x` is opaque: state it after a projection, through `pb_lift_pr1`
  and `ap10`, or prove the pointwise path with `path_prod`, as
  `hset_pair_apply` does. `subst` of a term of `Logic/Syntax` over a
  constant rebuilds its `Fin 0` function: keep constants out (2026-10-31).
- `nat_cring` proves an identity of naturals from `+`, `*`, `S` and
  numerals; the summands must be `nat_add`, `nat_mul` (`%nat`), not
  hierarchy `+` on `nat` (2026-10-22).
- `rewrite (integral_scal mu c)` or `rewrite (integral_plus mu)` leaves the
  `IsMeasurableMap` and `IsIntegrable` arguments as goals after the main one, though the
  hypotheses are in context: close them by number, `2: exact m.`, before the next tactic
  (2026-11-06).

## Other tactics: arguments, names and unification

- `inner_norm_triangle _ _` or `rewrite inner_norm_zero`, "has type forall v : ?V" or "2 goals are focused": the lemmas of `Topology/InnerNorm` take the inner product first. Write `inner_norm_triangle dot _ _`, `inner_norm_zero dot`, `inner_norm_zero_eq dot _ h`, `inner_norm_nonneg dot v` (2026-11-07).
- `pose proof (...) as o.` is "Syntax error: [simple_intropattern] expected":
  `o` is the composition notation, and is not a name (2026-11-06).
- `rewrite <- e` with `e : ... = 0` rewrites every `0` in the goal, the point
  `x := 0` of an `Un_cv (fun N => f N 0) 0` included, and the later steps fail with
  "Found no subterm matching": use `transport (Un_cv _) e` (2026-11-06).
- `Empty_rec (n e)` in a term such as `(0; fun n => Empty_rec (n e))`, "The term
  ... `n : z = p -> Type`": the first argument was taken as the result type, so
  `n e` is asked to be a type. Use tactics: `exists 0. intro n. destruct (n e).`
  (2026-11-06).
- `pose proof` then "Unable to unify" against a smooth function `(F; h)`: a
  proof made by `pose proof` is opaque, so the pair built from it is not
  convertible to the one in the statement. Bind such proofs with `set`
  (2026-11-05).
- `Section Theorem.`, "Syntax error: [identref] expected after 'Section'": the
  name is a keyword, as `Lemma` is. Name it `Main`. (2026-11-06)

- A positional `@`-application off by one, or a type mismatch at the next
  argument: a section variable or generalized instance binder is an argument
  only if the statement or proof uses it, so `@hinterp` takes no `Le`. Read
  the arguments with `About` first; a review's claim that a lemma needs
  `Funext` should be checked the same way (2026-10-31).
- "H is already used", "u is already used", "a is already used", "z is
  already used": a section variable's name may not be reused by `destruct
  ... as`, `pose proof ... as`, `intros` or a `Lemma` binder (a `Definition`
  and `fun` shadow silently), and an anonymous `` `{Funext} `` is named `H`.
  Pick section names no proof binds. A section over `{u : Bool}
  `{Univalence}` also adds an argument to every `@name _ X` (2026-10-30).
- Passing an instance by name, the error listing the possible names: use the
  generated binder name of a `!Class` binder, `IsMultilinear0`,
  `IsMultilinear1`, not `H1` (2026-11-05).
- A section variable `Context {rx : forall {a b : C}, hom a b -> P b -> P
  a}` loses the implicit binders, "`f` has type `hom a b` while it is
  expected to have type `cat_ob C`": bind `rx0 : forall a b : C, ...` and
  `Local Notation rx := (rx0 _ _)` (2026-10-30).
- An implicit argument not inferred through a definition unfolding to its
  type, "expected to have type PFam ?A ...", or the same type twice with
  `?A` in the second: give it, `PAgree (A := A) t b` (2026-10-29).
- `(x : GenEl (cube (S n)))` in a `Context`, "Cannot infer the implicit
  parameter Γ of IsNaturalEl": a context binder is elaborated alone. Write
  `GenEl (Γ := Γ) _` (2026-10-29).
- `pose (h := (p; tr x) : w ≤ v)`, "Cannot infer the implicit parameter n of
  tr": the cast does not unfold `≤`. Write `exist (fun p => ...) p (tr x)`
  (2026-10-30).
- A `match` pattern, "expected to be applied to N arguments": a constructor
  of an indexed inductive takes every argument after the parameters,
  implicit or not, `g3_ax _ _ _ _ _`, `ce_trans _ _ _ d1 d2`, `@mu_prj _ q`.
  Recursive calls of a `Fixpoint` with `{...}` binders may omit them;
  outside, pass `@sound_ctx` (2026-10-31).
- A mutual inductive over `Context {u : Bool}`, "false has type Bool while
  it is expected to have type RCtx": `u` is implicit on families too.
  `Arguments CtxEqU u _ _ : clear implicits.`, then `@ce_sym false`
  (2026-10-28).
- A record over a category and a family, as `GenericPredicate`, failing as
  `{| ... |}` or `@Build_...`, "`hom Γ ?S`" against "`?X -> ?H`": the field
  is typed before the parameters are known. `snapply Build_GenericPredicate`
  with one `exact` per field (2026-10-30).
- `pose proof (lemma ... ω hω ...)` not finishing in 45 s, `hω : ~ E δ ω`
  with `E` unfolding to the lemma's event: `assert (hω' : ~ <the lemma's
  event> ω) by exact hω`, then pass it (2026-10-24).
- `refine (L … _ _ …)^` or a long `exact` through a large unfolded
  definition, past 90 s or restarting the server: state the step as a lemma
  over variable inputs with every argument given. Writing every input of a
  composite took 23 s, while `_` with the value lemmas that fix them took
  0.02 s; keep such an application in one definition and refer to the
  constant (2026-10-29).
- "Stack overflow" at `refine (transport (fun w => 0 ≤ w) _ (lemma ...))` whose proof term is
  given inline: `pose proof` the lemma first, `generalize` its large term to a variable, then
  `refine` and `cring_paths` (2026-11-06).
- "Stack overflow" in a build at a later step, or running out of memory: a
  `path_contr` with both endpoints as holes in `refine (p @ _ @ q)`,
  `pb_lift_pr1 P _ _ _` with a local lemma, a hole unified against a body
  that is a characteristic map, as in `omega_and φ ψ` (status 137). Give one
  endpoint, name the equation, `unfold` the composites first, or close the
  `ap` step separately (2026-10-31).
- A `refine` or `exact` hole for `?P` solved with the wrong value or family:
  `pdef_pret _` by the last value in scope, `ap _ p` picking a tuple,
  `transport_pp` picking `trunctype_type`, a side function `s := fun _ _ =>
  e` from a goal already evaluated at a point. Give the value or family
  (2026-10-29).
- `(_; (h1, (h2, h3)))`, "cannot satisfy constraint", when the components
  give the value up to unfolding: write the value as the first component
  (2026-10-28).
- `ap (fun c => c.1 m g h) e`, or a `pagree_join`, failing when a type is
  only convertible: the lambda's domain is inferred, and unification does
  not unfold. Use a lemma, as `pfam_ap_value`, or apply to points, `intros m
  f h h'; exact (...)` (2026-10-29).
- A lemma `d / Q_two < d`, or a `transport` of `Q_mid_lt_r`, failing on two
  instances of `Q_two`: `pose proof (Q_mid_lt_r 0 d p)` then `unfold Q_mid`,
  and leave a `Qpos` a variable (2026-10-21).
- `conn_pointed_type` with `point BG` for `BG` built by `[T, (pt; tr 1)]`:
  the last goal `pt.1 = x` is unprovable. Pass `(point X; tr idpath)`
  (2026-10-22).
- Two `Finite` instances on one type, "Unable to unify" on `fcard` terms
  that print alike, or a `rewrite` timing out (`npatterns_fcard`): bridge
  with `ap (fun fY => @fcard _ fY) (path_ishprop _ _)`, or `fcard_equiv'
  equiv_idmap`, infer a corollary's type, or give a section only
  `Univalence` so every `Funext` comes from it (2026-10-31).
- A record field named `top` or `bot` declares the lattice operations again,
  which `check_standards` rejects: prefix them (2026-10-22).
- `exact (nd_ax (inl idpath))` or a bare `inl`/`inr` for `InList`, "`inl 1`
  has type `(?a = ?a) + ?B`": `InList` does not unfold at an unknown list.
  Use `inlist_here _ _`, `inlist_there b h`, and in natural deduction
  `nd_h1` to `nd_h3` and `nd_hyp` from `Logic/NdNegation` (2026-10-30).
- `Error: H already exists` at a `Context (H : ...)` after `` `{ExcludedMiddle} ``: Rocq names that
  unnamed binder `H`. Fix: name the variable otherwise (2026-11-05).
- `Syntax error: illegal begin of vernac` in the line after a comment holding `ins₀*)`: the `*)`
  closes the comment. Fix: write no `*` directly before `)` in a comment (2026-11-05).

## Other tactics: partial setoids and hyperdoctrines

- `Trunc_rec` into an inclusion read off an equation of partial setoid
  morphisms: the fibres' `≤` of `Logic/Hyperdoctrine` is not assumed
  propositional, so it comes `merely`. Assume `forall c (x y : P c), IsHProp
  (x ≤ y)` and eliminate with `Trunc_rec (IsTrunc0 := hle _ _ _) idmap`
  (2026-10-31).
- `{z0 : C}` for the terminal object: the partial-setoid files name it `z`,
  so a term argument `z` fails with "z is already used" (2026-10-31).
- `Build_PsMorphism tz PB _ _ ρ h`, the law `h` failing: partial setoids on
  one object share `ps_ob`, so unification picks the wrong ones. Write them
  out, and name `(X := …)` (2026-10-31).
- `@cat_comp PSC` outside `Logic/PartialSetoidProduct`, no `CatComp`:
  compose with `ps_hom_comp tz PB D` (2026-10-31).
- `ps_pair_at tz PB D _ _ u v`, with factors as holes: `ob
  (prod_partial_setoid ..)` reduces only once `?W` is known. Name them. To
  fix `pbpr1`'s objects, ascribe `(pr2 : hom (prod A B) B)` (2026-10-31).
- `hd_times_pr1 _ _ _` under `^` or `ap`, a mismatch at `?BP ?b0 ?s`: give
  all three, `hd_times_pr1 (pbprod_binproduct tz PB) XY s` (2026-10-31).
- "Could not find an instance for ?imp0", for a definition taking `imp0`,
  `ex0`, `all0` but not `D`, named from another file: give `(imp0 := imp0)
  (ex0 := ex0) (all0 := all0)` (2026-10-31).
- A Bool `Example` not computing with `imp0` as `fun _ => Heyting.himp`,
  since search finds other instances: write `fun _ => @Heyting.himp Bool
  meet_bool join_bool top_bool bot_bool Heyting.isheytingalgebra_bool`
  (2026-10-31).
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

## Other tactics: cubes, presheaves and Kan fibrations

- In a `Build_NatTrans` between presheaves on `cart_cube`, `g : hom m k` is
  in `opposite cart_cube`, and `assoc g f _` fails, "is expected to have
  type hom k ?c". `change (hom (A := cart_cube) k m) in g` (2026-10-29).
- On `cart_cube`, a `Build_Functor` on `opposite cart_cube` with `fun c =>
  Build_HSet (DSieve c)` leaves `IsHSet` as a goal: pass it (2026-10-29).
- In a section over `cart_cube`, `pshpic : forall I : cart_cube, ...`
  written out gives its own universes, and `psh_pi_ty ... A B` never
  finishes elaborating: declare `Γ`, `A`, `B` first, and read the
  hypotheses' types off the Π-type by `ltac`, as `KanPiApp` does with
  `pi_at` (2026-10-29).
- `snapply (Build_CodePsh ... (fun a b f w => (El_sigc _ _)^-1 ...))`, "a is
  already used" later: it keeps the binder names. `refine (Build_CodePsh ...
  _ _)`. After `path_codepsh` with `idpath`, `apply ap` cannot see through
  `transport ... 1`: `refine (ap (El_sigc _ _)^-1 _)`. A `pose` of
  `path_forall` with `t`'s type left open ran out of memory: state it with
  `assert` (2026-10-29).
- `(u; idpath)` with an ascription `: hom ((I; γ) : elements Γ) (J; fmor Γ u
  γ)`, "Cannot infer this placeholder", and `(L; cat_id L)` of a
  representable: use `elem_mor K u γ`. For `(u; e)` out of a comprehension,
  `cbn in u, e. destruct e`. A path of codes left as an evar took 25 s: give
  it (2026-10-29).
- A pair in the elements of `yoneda_obj K c`, "cannot satisfy constraint
  `cat_hom K c c0 == cat_hom K c0 c`": take `c d : opposite K`, `u : hom c
  d`, and `@id_left K _ _ _ _ d c u` for the laws (2026-10-29).
- `path_codepsh_pointwise` with `p @ q` inline, "Unable to unify `cat_idm
  ...` with `e.2`": state the path as a lemma and pass its name. `match
  goal` on `cpsh_mor_elem` picks the outer `cpsh_mor`: pass the morphisms
  (2026-10-29).
- A code `(El_pshpic _ _)^-1` of an inline Π-term, `unfold` and `rewrite
  !eisretr` hanging or over 4 GB: define the Π-term alone (`glue_fam_tm`),
  and use `eisretr _ (glue_fam_tm f)` through `ap`, never unfolding the
  code. For `elv_transport`, pass the family (2026-10-29).
- `KanPiApp.elv_transport (fun B => cpsh_ob B (m; x m f)) e y`, "`(m; x m
  f)` has type `{x : _ & ?P x}` ... `cat_ob ?D`": annotate `fun B : Ty Δ =>
  ...` (2026-10-30).
- `ap elv q`, or of a value transported along a path of types, elaborating
  at `default_TruncType`, failing to compose: write `ap (elv (U := U) (El :=
  El) (u := cpsh_ob T _)) q`, or `(El := El)` (2026-10-29).
- `elv_cpsh_mor C P Q f f' idpath ey`, failing for `f` a `restr_lift` and
  `f'` a pair: pass `_` for the arrow equation and close with `1:
  reflexivity`. Generic lemmas over `Θ : Psh` may need `@elv_pfam _ U El Ext
  B ...`, `@elv_cpsh_mor _ U El Ext B (cube k) (cube j) ...` (2026-10-29).
- `kan_comp_elv` or `elv_pfam` on an `elv` typed in `A` with values in
  `psh_ty_mor (incl Γ φ) A`, failing to unify `cpsh_ob A (m; _)`: name the
  lines and family, `kan_comp_elv (C := psh_ty_mor ...) (x := ...) (x' :=
  ...)`, and ascribe a `Cap` or `Tube` as a `PFam` (2026-10-29).
- `refine (elv_pfam_line _ _ m f h @ _)`, against `pfam_push σ E xn (...)`:
  bind the path and family with `match goal with |- elv ((transport _ ?P
  ?w).1 m f h) = _ => ... end`, and pass both. An agreement needs a cast `(a
  : PAgree (A := E) (pfam_push ...) (pfam_push ...))` (2026-10-29).
- A `Tube A x φ` or `Cap A x r` to `pfam_join`, `pagree_join`,
  `pagree_join_l` or `_r`, failing since `S` is pulled back along `cube_wk`:
  give `(A := E) (S := ds_pull ...) (S' := ds_pull ...)`, unfolding
  `path_tube`; or destruct `ds_holds_or (ds_pull β wk) (ds_pull S wk) f`
  first. `elv_pfam _ q _ _` under `pfam_push` needs the family (2026-10-29).
- `cap_read`, whose `PFam` has two universes identified, not fitting
  `kan_comp`'s `Cap` over section variables: pass it through `pfam_mono (fun
  _ _ p => p)` (2026-10-29).
- `exact` of a lemma on `PresheafGlueFibre.unglue` stated with `(unglue_map
  w).1`, timing out at 30 s: restate with `(ungl w).1`, proved by `exact` of
  the first (2026-10-29).
- Over `El : U -> HSet`, `transport (fun t => El (@?F t)) ?p ?w` not
  matching, as `El u` is a coercion: transport along `El` itself, `transport
  El (ap F p) w`, closing with `transport_pp El` (2026-10-29).
- A lemma on `transport _ e` with `e` left to unification, or written
  `(cat_id a).2`: both ends may be set to one type. Take `e` from the goal,
  or `rewrite`, and give a code path by `unshelve refine (lemma _ _ _ _ @
  _); [exact idpath | ...]` (2026-10-29).
- One `exact (p^ @ ap F (t.2 _ _ _ _ _ h _ e q) @ (lemma ...)^)` through a
  restricted tube: split with `refine (_ @ _)` and give the restricted
  problem, `genel_restrict (cube_lift h) x`, `tube_restrict h t`
  (2026-10-29).
- `pagree_mono` with an inclusion proved inside another definition: state
  the agreement as a lemma on that definition (2026-10-29).
- `id_ext_line` or `coe_ext_same` with pointwise paths inline, failing on
  `?ρ`: use named holes `?[pb]` and fill with `exact` of a term `pose`d
  before. `path_fill_line` after `path_fill_subst`: give the families, with
  `isnaturalel_restrict (cube_wk n) (isnaturalel_push σ xn)` (2026-10-29).
- Reading a path of natural transformations at a point: `ap (fun s =>
  nt_component s m) P` fails since the component is a `hom` of
  `hset_precategory`, and `ap (fun T : NatTrans _ _ => T m g) p`, "Illegal
  application (Non-functional construction)", needs the presheaves named.
  Use `ap (fun T : NatTrans X Y => T m w) p`, or `ap10 (apD10 (ap
  (@nt_component _ _ _ _) P) m) z`; `components_of` is not a name here
  (2026-10-29).
- A line equal to `genel_restrict h x` only pointwise needs no congruence
  lemmas: state the lemma at any `x'` with a pointwise path, then
  `path_forall` twice and `destruct` (2026-10-29).

## check_standards

- `check_standards` rejecting a name declared in two files, `Local` or not,
  even if they never meet, and reporting only the first kind of failure, so
  a fix can surface the next only after another `make verify`: search each
  new name with the rocq-search skill and grep `theories/` first. A general
  lemma may already exist under that name, as `integral_agree` did
  (2026-10-31).
- An `Optimization` file may not import `Combinatorics`, so
  `ListSum.sum_fin` is out of reach: write a sum over `Fin K` as `dot`,
  which is `sum_fin K (fun i => u i * v i)` by definition, usable by
  conversion in a higher layer (2026-11-01).
- A concept-map row is limited to 500 characters (`MAX_MAP_ROW`), and
  the limit fails only at the end of `make verify`, after the build: a
  sweep note added to a row should be a few words, the detail going to
  the ledger note; run `python3 scripts/check_standards.py` before
  `make verify` (2026-11-07).
- A comment line in a `.v` file that begins with a declaration keyword,
  such as `Corollary B.4, p. 35:38`, counts as a declaration of `B`, and
  can fail the check for a name declared twice: rewrap so that a citation
  of a numbered result does not start a line (2026-11-08).
- The script finds the map's section files and the other documents it
  checks with `git ls-files`, so a new, untracked `.md` file is not
  checked: batch 103 split the map into new files, `make verify` passed,
  and ten rows over 500 characters surfaced only in the next batch. Run
  `git add` on new documents before `make verify` (2026-11-11).

## New files

- `Section Theorem.`, "[identref] expected after 'Section'": `Theorem` is a
  keyword (2026-11-05).
- A planned file name already taken by an unrelated batch's file,
  overwritten and restored from git: before creating a file, run `git
  ls-files theories | grep <Name>`, and for a lemma the hint does not list,
  `Search` its statement with the rocq-search skill (2026-11-04).
- "Lexer: Unterminated comment" at the end of a new file: a title in italics right after a parenthesis, `(*Manifolds and Differential Forms*`, opens a nested comment in the header. Put the title outside parentheses (2026-11-05).
- A header citing an upstream line range or declaration copied from memory or from upstream's own comment: section 31's EMSpace ranges were off by two to five lines at the pinned commit, and Coq-HoTT's `Homotopy/Hopf` cites arXiv 2301.02636v1's Proposition 2.19, which is 2.15 there, with the authors misnamed. Print the range's first and last lines from the pinned checkout (`awk 'NR==a||NR==b'`), and read a paper upstream cites before repeating the citation (2026-11-07).
- A cited work's PDF that the author's page no longer serves (the LMU links for Hofmann, "Syntax and semantics of dependent types", return HTML): try the Wayback Machine, `https://web.archive.org/web/2016/<the old URL>`, before marking the source unread. Hofmann's 54-page preprint came that way on 2026-11-07, after three batches had marked it unreadable.
- A cited PDF whose extracted text is symbol soup (Fiore, PPDP 2002, and Altenkirch, Hofmann and Streicher, CTCS 1995, on their authors' pages): grep finds only the headings, so render each page the citation names and read the image. Such author's copies carry no printed page numbers; cite them as "author's copy" with the PDF page (2026-11-07).
