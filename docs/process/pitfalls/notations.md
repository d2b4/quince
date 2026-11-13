# Pitfalls: Notations

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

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
- "Argument a was previously inferred to be in scope hierarchy_scope but is
  here used in the empty scope stack" `[inconsistent-scopes]`, on a `Local
  Notation name a := (... (fun _ => a) ... (a ≤ c) ...)`: the notation
  variable stands both under `≤`, which gives it `hierarchy_scope`, and as a
  bare lambda body, which has no scope. Mark the bare use, `(fun _ =>
  a%hierarchy)` (2026-11-12).
