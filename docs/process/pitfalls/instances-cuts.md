# Pitfalls: Instance search: missing or wrong instances, on the cuts

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one. These traps come from the reals being
Dedekind cuts (`Reals/Dedekind`): `R`'s structure, `R_structure`, takes
`ExcludedMiddle` and `Univalence`, and declarations bind `lem` and `ua`
themselves. The other instance traps are in
[instances-missing.md](instances-missing.md).

- "Could not find an instance for `IsCommutativeMonoid plus 0`", or UNDEFINED EVARS for
  `Zero R`, `One R`, `Neg R` and `IsRing R` from `sum_fin_plus` or `ring_distr_r`, in a
  section over only `` `{Funext} ``: the reals' ring instances take `Univalence`. Add
  `` `{ua : Univalence} `` to the section's `Context` (2026-11-20). An error inside an
  inner `Context` is printed at the whole command, as `UNDEFINED EVARS` or "Could not
  find an instance … ?lem", not at the binder; under `hierarchy_scope` almost any binder
  over `R` (`0`, minus, `Rabs`, the order) needs `lem` and `ua`: bind them at the start
  of that `Context` (2026-11-19).
- "Could not find an instance for "Measurable R"" (or "Funext", or
  UNDEFINED EVARS for `lem` and `ua`) at an inner section's `Context`
  line, though no identifier of the `Context` takes the hypotheses: the
  instance comes in through an implicit argument, as `Measurable R`
  under `IsMeasurableMap`, `Funext` under `IsC1DiffeoOn`, or `lem` under
  `Rdist`, `is_open` or `continuity_pt`. A check of the `Context`'s
  identifiers misses it; the build finds it. Bind
  `` `{lem : ExcludedMiddle} `{ua : Univalence} `` (those it needs) at
  the start of that section's own `Context`, by the owner's decision of
  2026-11-19 (night) in [decisions.md](../decisions.md) (2026-11-19).
- Argument positions and names that shift once a declaration binds
  `lem` and `ua` itself, the section's variables coming first: "The term
  "Ω" has type "Type" while it is expected to have type
  "ExcludedMiddle"" (or an `Open X`/`Measurable R` instance not found) at
  a use `@foo _ _ X ...`; "Wrong argument name H1 (possible names: lem
  ua X H ...)" at `(H1 := m)`, the anonymous binders renamed; "Flag
  "rename" expected to rename lem into c" (or `lem` and `ua` made
  explicit, "The term "nE v" has type "R" while it is expected to have
  type "ExcludedMiddle"") at an `Arguments` line after the section; or
  `@lemma _ _ inst _ y` taking the wrong argument. Give arguments by
  name, `(measurable_fst (X := A) (Y := B))`, `(IsMetric0 := inst)`,
  rather than by position; reorder `@` uses to `About`'s `Arguments`
  line; and in an `Arguments` command list `{lem ua}` where they now
  stand, also on a line that ends before them, or write it inside the
  section as `#[global] Arguments c {f X e} _`. Every file calling the
  lemma breaks too: grep for `(H1 := ` and for `@` calls of it
  (2026-11-19).
- "Expected a single focused goal but 2 goals are focused" after a
  `rewrite foo` or `apply foo`, the extra goal `Univalence` (or
  "Unable to find an instance for the variables lem, ua"): once a
  declaration of an inner section binds `` `{ua : Univalence} `` itself,
  the closed section puts its section variables first, so `foo` reads
  `forall {A} (p : Pmf A) {ua} ...`; `rewrite` and `apply` leave an
  instance argument that follows an explicit one as a goal. Give the
  explicit argument, `rewrite (foo _)` or `apply (foo p)`, which
  elaborates the term and resolves the instance; `rewrite !(foo _)`
  still rewrites at several different `p` (2026-11-19).
- "Unexpected explicit argument" at a named argument
  `(IsMeasurableMap0 := ...)`, or "The term ... has type
  "IsMeasurableMap ... -> ..." while it is expected to have type
  "?y = ?z"", at a call written `(foo g h) phi`: the parentheses close
  the application, so the instance binder after `phi` is neither inserted
  nor reachable by name. Write `foo g h phi` (2026-11-19).
- An instance that takes a moved non-class binder (`hg`, `hrho`,
  `hs : forall k x, F k ...`, `hg : is_cond_exp_pos ...`) as an explicit
  argument, so that search no longer finds it: "Could not find an
  instance for "IsMeasurableMap ..."" for the declarations after a
  `Local Instance`; "The following term contains unresolved implicit
  arguments" at a `Definition` whose body leaves the instance as `_`; or
  "UNDEFINED EVARS" listing every class argument of a statement (`lem`,
  `ua`, `IsMeasure0`, `Mult R`, ...) when one instance in it, as the
  `IsLp` of `l2_class (pmeasure P) (Ys n)`, comes from a `Global
  Instance` taking such binders. In a proof, `pose proof (inst hg).`
  before the step puts it where search looks; in a term, `let i := inst
  hg in ...`; in a statement, give that one instance by name,
  `(IsLp0 := islp_noise mb hb0 hb1 n)`, and the rest resolve. A binder
  whose type is a class (`mg : IsMeasurableMap g`) needs nothing: search
  fills it from context (2026-11-19).
- "Attempt to save an incomplete proof (the proof term is not
  complete)" at `Qed`, or `cring_paths` failing with "The term "1" has
  type `List.cons ... = List.cons ...`", after `refine (tr (g k; ...))`
  or `refine (g he; ...)` where `g` binds a class binder
  (`` `{IsMeasure0 : !IsMeasure mu} ``): the instance is left a shelved
  evar, and two copies of `g he x` differ in it. Give it by name,
  `lpf_neg_part (IsMeasure0 := IsMeasure0) k` (2026-11-19).
- `clear - h1 h2` before `linarith` over `R`, or a bare `clear.`, in a
  section over `ExcludedMiddle` and `Univalence`: it clears `lem` and
  `ua`, and `linarith` then finds no `IsOrderedField R`, or the
  `cring_paths` after it runs out of memory. Keep them, `clear - lem ua
  h1 h2`. A lemma takes a section variable only if its proof term uses
  it (2026-11-18).
- "ua is already used" (or "lem is already used"): a proof names a
  hypothesis `lem` or `ua` that the section already binds. Rename it,
  `hua` (2026-11-18).
- `rewrite <- (fsum_zero (X := X))` before `fsum_le` fails with "Could
  not find an instance for ... `Operations.Plus R`,
  `IsCommutativeMonoid0`": the rewrite leaves the sum's instances to
  search, which does not find them for the cuts. `apply fsum_nonneg`
  states it at once (2026-11-18).
- An instance in the context, `` `{HasTrChoice 0 nat} ``, not found for
  `tonelli_r` ("Could not find an instance for "HasTrChoice 0 nat""; its
  universe differs): give it, `(HasTrChoice0 := HasTrChoice0)`, and
  `pose proof` the `IsMeasure` instances first. `exact` of a lemma whose
  predicate lives at the universe of `Rle` fails ("Unable to unify "H
  (preimage g (ray_e t))""): `refine (transport is_measurable _ h)` and
  `path_subset` (2026-11-18).
- A section over `` `{ExcludedMiddle} `{Univalence} ``: `#[export]
  Hint` there fails with "This command does not support the export
  attribute in sections", an `Ltac` defined there is gone after `End`
  ("The reference ... was not found"), and a file-level `#[local]
  Existing Instance` inside it is lost where the section closes: close
  the section around them, and put the instance before it. A `Hint
  Resolve` of a lemma taking the two hypotheses is dropped by `auto`
  ("No applicable tactic" from the tactic using the database), since its
  conclusion does not determine them: write `Hint Extern 1 (<conclusion
  pattern>) => simple apply <lemma>`, as `Reals/Positivity` does
  (2026-11-18).
- "Cannot infer the implicit parameter Le of le whose type is "Le R"
  (no type class instance found)" from `Build_HProp (… ≤ …)` in a
  definition over only `` `{Funext} ``: `Rle_ishprop` takes
  `Univalence`, and the failed `IsHProp` search is reported as the
  missing `Le R`. Bind `` `{ua : Univalence} `` instead (2026-11-20).
- `Axioms.archimedes`, qualified, not found: `Reals/Axioms` only
  re-exports `Reals/Dedekind`; write it unqualified. A `refine` that left
  a `Decidable (… < …)` goal for `Rle_lt_dec` gets it from `lem` by
  search, leaving no goal for the next tactic (2026-11-18).
- An `Example ... : P x = Build_HProp (...) := idpath` that fails with
  "cannot unify": the two `Build_HProp`s carry different proofs that the
  order is a proposition (`Rle_ishprop` against `preorder_mere ...`),
  equal only up to a path. Prove it with `unfold` of the definitions,
  then `apply ap, path_ishprop` (2026-11-18).
- A lemma over `R` takes `ExcludedMiddle` it does not need (the audit's
  count, or `Print Assumptions` naming `ExcludedMiddle.LEM`): with an
  `ExcludedMiddle` in context, instance search reached the strictly
  ordered ring and its parts through `archimedean_field_ordered_field
  R_archimedean_field`. `Reals/Structure` cuts that path and gives the
  constructive monoids, group, order laws and `Rle_ishprop` as instances
  of their own, since its first `Hint Cut` leaves no other path to them;
  check with `Set Printing Implicit. Check (lemma : statement).`
  (2026-11-19).
- "Could not find an instance for "Finite DecRule"", "Funext", or
  "Cannot infer the implicit parameter DecidablePaths of dec_paths" after
  removing a section's `` `{Funext} `` because its declarations bind
  `ua` (S15-18): a `Definition`, `Fixpoint`, `Instance` or `Example` of
  the section that binds no `ua` used it, often through `finite_forall`
  or the decidable paths of a finite type. Give that declaration its own
  `` `{Funext} ``; a `Context` hypothesis that needs it (`hK : 0 < K`
  over a count of finite functions) moves onto the declarations that use
  it. A sed over binders leaves trailing spaces that `check_standards`
  fails on (2026-11-20).
- "Wrong argument name H0 (possible names: M H n I lem ua ...)" after
  dropping a declaration's `` `{H : Funext} `` (S15-18): the binders
  after it that Rocq named automatically (`H0`, `H1`, ...) shift down by
  one. Rename the caller's `(H0 := ...)` to the name the error lists, as
  `Differential/HalfBoundary`'s `boundary_point_model` did (2026-11-20).
- No error, but a statement that took `Funext` now takes `Univalence`,
  after removing `` `{Funext} `` from a `Context` that also binds
  `` `{ua : Univalence} `` (S15-18): a declaration that used only
  `Funext` now draws it from the section's `ua`. The build cannot see
  it; compare which declarations' `About` names `Univalence` before and
  after, and give each such one its own `` `{Funext} ``, as
  `DeepLearning/LinearAttention`'s `array_of_matrix_outer` (2026-11-20).
- "Expected a single focused goal but 2 goals are focused" after
  removing a section's `` `{Funext} `` (S15-18): a declaration with no
  `ua` calls a lemma that takes `Funext` through `refine`, which leaves
  the instance it cannot find as a goal instead of failing, so the build
  reports the next tactic rather than "Could not find an instance". Give
  the declaration its own `` `{Funext} ``, as `Analysis/PolyFun`'s
  `polyfun_pow` (2026-11-20).
- No error, but a declaration takes `Univalence` that took only
  `Funext`, after removing `` `{Funext} `` from a section that binds
  `` Context `{Univalence} `` partway through (S15-18): the declarations
  after the second `Context` that used only `Funext` now draw it from
  `ua`. End the section at the second `Context` and open another, so
  the first part keeps its `` `{Funext} `` and the second binds only
  `Univalence`, as `Topology/TopAdjunction` did (2026-11-20).
- "UNDEFINED EVARS: ?X == [...] |- Funext] (parameter H of closed)" on
  a section `Context` (S15-18): a `Context` hypothesis's type (`cA :
  closed A`) needs `Funext`, and the section's `` `{Funext} `` is gone
  while its declarations bind `ua` themselves. When every declaration of
  the section binds `ua`, move `` `{ua : Univalence} `` into the
  section's `Context` ahead of the hypothesis and drop it from the
  declarations; only the order of implicit arguments changes, as in
  `Topology/MetricUrysohn`'s section `Disjoint` (2026-11-20).
- "The term "n" has type "nat" while it is expected to have type ..."
  at an `@f _ _ n` after dropping `f`'s `Funext` (S15-18): an explicit
  application lists one placeholder too many. Remove one `_`, as
  `Measure/VecBoxUnique`'s `@is_vec_box _ n` (2026-11-20).
