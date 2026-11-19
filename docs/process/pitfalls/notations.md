# Pitfalls: Notations

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

## Scopes and numerals

- `%type` or `%nat` around a term reaching into its arguments: "`c` has
  type `C` while it is expected to have type `Type`", "has type Type while
  it is expected to have type nat", "has type nat while it is expected to
  have type Type", "c has type R while it is expected to have type nat",
  "Could not find an instance ... `Mult Type`". A scope delimiter reaches
  into `=` and into every argument with no scope of its own. Under
  `hierarchy_scope` or `nat_scope`, `*` in `{x : A & P * Q}` is
  multiplication and `+` in `(n = a) + (n = b)` is addition, while
  `(... = npow (1 + Ci * z) n ...)%type`, `{N' : nat & ((N' + n = N) *
  T)%type}` and `(matrix_rank (fun u v => c * (q u * q v)) <= 1)%nat` read
  the inner operations at the wrong type. Write `prod`, `sum` and `leq`,
  which need no scope, or mark the inner term, `(1 + Ci * z)%hierarchy`,
  `(N' + n)%nat`. In a file importing only HoTT's `Basics` and `Types`,
  `+` is the sum type even under `%nat`, as in `Tm Sg (sig_bind c i + n)`:
  import `Spaces.Nat.Core`. (`Fin (k + m)` parses all the same, through
  `Fin`'s argument scope.) In a file that opens `pointed_scope`, `A * B`
  is the pointed product: write `(A * B)%type` for the product of types
  (2026-11-17).
- A numeral or operator at type `nat` or `Int` under `hierarchy_scope`:
  "Cannot infer the implicit parameter One of one whose type is `One nat`",
  "Could not find an instance ... `Plus nat`" or "`Inv nat`", "cannot unify
  trunc_index and nat", "has type trunc_index", or a numeral argument that does
  not reduce a `match` on `nat`. A numeral is the operation unless the argument
  carries `nat_scope`, `n / b` is the field's division, and with
  `Truncations.Core` imported, or inside `change (...)` and in the argument of a
  hypothesis such as `IH m.+1`, a bare `0` or `n.+1` can read as a `trunc_index`.
  Write `1%nat`, `0%nat` or `O`, `(7%nat; isprime_7) : Prime`, `p <> 2%nat`,
  `legendre p 2%int`, `(n.+1 / b)%nat`, and `S n` in a hypothesis. In a
  `Context`, as `Context (f : (Fin (n + m) -> R) -> ennreal)`, `Fin (n + m)`
  fails with "`Plus nat`" even where the same file's `Lemma` statements parse
  it, and `(n + m)%nat` fails the same way: write `Fin (Core.nat_add n m)`
  there; the statements that use `f` may keep `n + m` (2026-11-17).
  A section variable moved onto its declarations loses the argument
  scopes it had as a section variable: `hQ (length w).+1`, `hQ 0` and
  `hQ 1` with `hQ : forall K, ...` read `.+1` as `trunc_index` and the
  numerals as the field's; write `hQ ((length w).+1)%nat` and `hQ 0%nat`
  (Differential/Hadamard, 2026-11-19, step (51)).
- A numeral alone on a side of `=`: it reads as `idpath` ("a term of type
  `?a = ?a`" expected to be `R`), or, with `Analysis/Complex` imported, an
  equation between numerals alone such as `assert (z : 2 * 1 = 2) by
  ring_paths` elaborates in `C` and fails to unify with the goal in `R`.
  Inside a `path_scope` notation such as `p @ q`, the operands of the
  operations and the arguments and casts of type `R`, `Q` or `C` read in
  `hierarchy_scope`, but a numeral that is a whole side of `=`, or cast to a
  variable carrier, reads as `idpath`. Write `x = (1 : R)`, `(x =
  1)%hierarchy` or `(2 : R) * 1 = 2`. `fun _ => 1` where the body's type is
  open (`fsum_ext`, `fprod_ext`) does the same: write `(fun _ : X => (1 :
  R))`; so does a numeral argument outside `hierarchy_scope`'s reach, as
  `fps_const_mult 1 f n` ("The term "1" has type "?a = ?a" while it is
  expected to have type "R""): write `one` or `(1 : R)`. Numerals read in `hierarchy_scope` are terms `1 + (1 + ... 1)`, and
  `- n` is `neg n`, so `6` is not `2 * 3` up to syntax; relate them with
  `ring_paths` (2026-11-17).
- `[j]` or `[l, j]`, "Unknown interpretation for notation "[ _ ]"": the list
  notations are in `list_scope`. Add `Local Open Scope list_scope.`
  (2026-11-05).
- `rewrite` turning `a - b` into `a + - b`, or `x / y` into `x * / y`, changes
  nothing: each is notation for the other (2026-10-21).
- `sum_fin_plus` or `sum_fin_ext` over a product on `Fin n`, a hang or a
  failed unification inside `zmod`: a product is `@sum_fin A mult one n f`,
  and unifying `?f k * ?g k` with a class unfolds the quotient. Give `A`,
  `mult`, `one` and both integrands (2026-10-22).
- `3%pos`, "The term "3" has type "BinInt" while it is expected to have type
  "Pos"": the numerals of `Pos` come from `Numbers/PosNumerals`' `Number
  Notation`, not from `Numbers/Pos`, and without it the numeral is read in the
  open `binint_scope`. Import `PosNumerals`; only `1` (`xH`) and the digit
  notations `p~0`, `p~1` are in `Pos` itself (2026-10-23).

## Names that clash

- A variable named `o`, `oD` or `oR`, syntax errors "[open_binders] expected
  after 'fun'", "[simple_intropattern] expected after 'as'", "[name]
  expected after '('", "[term level 200] expected after '('", and at `{o : T
  & P o}`, "'{' or [term level 99] expected": these are
  tokens of HoTT's composition notations. `oR` and others come from
  `Reserved Infix` in `HoTT/Basics/Notations.v`, so `Locate "oR"` finds
  nothing. An unexplained syntax error at a short name is this: rename it,
  as `odom`, `oDk`. Likewise `π` is a notation once HoTT's `Basics` is
  imported ("Unknown interpretation for notation"), and `φ⁺` is not an
  identifier ("Lexer: Undefined token"): name them `pe` and `φp`
  (2026-11-16).
- A section variable or binder named `S`, "Illegal application", "The term t
  has type nat while it is expected to have type Fin N", or a type error
  about the family: it hides the constructor `S` of `nat`, in `ap S e`, `tr
  (S n; u)` and `cube (S n)`. In a `match` pattern, "Unknown constructor:
  Datatypes.S": HoTT's `nat` is not Stdlib's, so that path does not name
  it. Name the variable otherwise, or write `n.+1` (2026-11-17).
- `measurable_bot` or `measurable_join` with `Measure/Borel` imported are
  Borel's lemmas about the generated σ-algebra: write
  `SigmaAlgebra.measurable_join _ _ mU mV` and `@SigmaAlgebra.measurable_bot
  R _ _` (2026-10-24).

## Local Notation

- `Local Notation` with the name of a constant the same file declares: this is
  not allowed; rename one (2026-10-29).
- `Local Notation W e := (M N1 I P S ob V (w e).1 (w e).2)`, "Illegal
  application": a notation must stand for one term, not the arguments of
  several lemmas, so this parses as `M` applied to the rest. Write them out
  (2026-10-28).
- `@f n` with `Local Notation f := (M.f U0 El0)` reads `n` as the next
  explicit argument, though `f x xn ...` works applied. Write `@M.f _ U0 El0
  n` there (2026-10-29).
- "Expected a single focused goal" after `integral_plus`, with a section
  `Local Notation` that is a `fun`: the lemmas' results are beta-redexes,
  `pose proof` keeps the redex, instance search does not see through it, and
  the `IsIntegrable` arguments stay as goals. `cbn beta in ia, ib`
  (2026-11-05).
- "Argument a was previously inferred to be in scope hierarchy_scope but is
  here used in the empty scope stack" `[inconsistent-scopes]`, on a `Local
  Notation name a := (... (fun _ => a) ... (a ≤ c) ...)`: the notation
  variable stands both under `≤`, which gives it `hierarchy_scope`, and as a
  bare lambda body, which has no scope. Mark the bare use, `(fun _ =>
  a%hierarchy)` (2026-11-12).

## Printing

- `Search` and `About` print `HasTrChoice 0 nat` as `Projective.HasOChoice
  (Core.Tr 0) nat`, so a grep of their output for `HasTrChoice` calls the
  hypothesis unused: look for `HasOChoice`, and confirm by compiling a scratch
  copy without it (2026-11-06).

## Sections

- "The reference `softmax_iter` was not found in the current
  environment" in a file importing one whose statements were moved into
  `Section Classical`: a `Notation` without `Local` at the top of a
  section ends with it. Close the section before the notation and open
  it again after (MDP/SoftmaxRate). A qualified `Completeness.is_upper_bound`
  is not found on the cuts, where `Reals/Completeness` re-exports the
  name from `Reals/Dedekind`: write what the notation abbreviates,
  `@CompleteField.is_upper_bound_pred R R_le` (MDP/SoftmaxVanish)
  (2026-11-18).

## Implicit arguments under a notation variable

- "The term `hp` has type `...` while it is expected to have type
  `ExcludedMiddle`", from a notation `steps ... f := (f k a b ... hp ...)`
  whose head `f` is a notation variable: the term put in for `f` is
  applied by position, and an implicit argument after explicit ones
  (`` `{lem} `` bound per declaration, after the section's variables) is
  not inserted. Give it as `_` in the notation's body
  (Complexity/AkraBazziPerturbed) (2026-11-19).
- A `Let x := t.` in a section whose body names a binder moved onto the
  declarations can be replaced by `Local Notation x := (t).`, the binder
  then becoming the notation's parameter. Not when a proof unfolds it:
  `unfold x` on a notation is a syntax error ("[unfold_occ] expected"),
  as in Topology/LaxMilgram's `Let A`; keep such a `Let` (2026-11-19).
- An existing `Local Notation x := (t)` (or a `Let x := t` that the
  rewrite turned into `t hf hp` by adding moved arguments) whose body
  names a moved binder fails with "The reference hp was not found":
  give the notation the binders as parameters, `Local Notation x hf hp
  := (t)`, and write each use `(x hf hp)` (MDP/TsitsiklisBeta,
  Complex/CGoursatVertex, 2026-11-19, step (47)).
