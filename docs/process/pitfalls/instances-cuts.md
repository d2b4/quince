# Pitfalls: Instance search: missing or wrong instances, on the cuts

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one. These traps come from the reals being
Dedekind cuts (`Reals/Dedekind`): `R`'s structure, `R_structure`, takes
`ExcludedMiddle` and `Univalence`, and declarations bind `lem` and `ua`
themselves. The other instance traps are in
[instances-missing.md](instances-missing.md).

- "Could not find an instance for `IsCommutativeMonoid plus 0`" (or
  `Measurable R`, `Funext`), "Cannot infer the implicit parameter Le of
  le … "Le R"", or UNDEFINED EVARS for `Zero R`, `One R`, `IsRing R`,
  `lem` or `ua`, at a section's `Context` line or at the whole command:
  the reals' ring instances and `Rle_ishprop` take `Univalence`, and
  almost any binder over `R` under `hierarchy_scope` (`0`, minus,
  `Rabs`, the order) needs `lem` and `ua`, also through an implicit
  argument no identifier shows (`Measurable R` under `IsMeasurableMap`,
  `Funext` under `IsC1DiffeoOn`, `lem` under `Rdist`, `is_open` or
  `continuity_pt`). The error is printed at the whole command, not at the
  binder. Bind `` `{lem : ExcludedMiddle} `{ua : Univalence} `` (those it
  needs) at the start of that `Context`, as
  [proofs.md](../../standards/proofs.md) says, in place of a lone
  `` `{Funext} `` (2026-11-20).
- Argument positions and names that shift when a declaration gains or
  loses a binder (binding `lem` and `ua` itself, the section's variables
  then coming first; or dropping a `` `{Funext} ``): "The term "Ω" has
  type "Type" while it is expected to have type "ExcludedMiddle"", or
  "The term "n" has type "nat" while it is expected to have type …", at
  a use `@foo _ _ X …`; "Wrong argument name H1 (possible names: lem ua X
  H …)" at `(H1 := m)`, the automatic names `H0`, `H1`, … renamed or
  shifted by one; "Flag "rename" expected to rename lem into c" at an
  `Arguments` line after the section. Give arguments by name,
  `(measurable_fst (X := A) (Y := B))`, rather than by position; count
  `@` placeholders against `About`'s `Arguments` line; in an
  `Arguments` command list `{lem ua}` where they now stand, or write it
  inside the section as `#[global] Arguments c {f X e} _`. Every caller
  breaks too: grep for `(H1 := ` and for `@` calls (2026-11-20).
- "Expected a single focused goal but 2 goals are focused" after
  `rewrite foo`, `apply foo` or `refine (foo …)`, the extra goal an
  instance (`Univalence`, `Funext`), or "Unable to find an instance for
  the variables lem, ua": an instance argument that follows an explicit
  one, or that search cannot find, is left as a goal instead of failing,
  so the build reports the next tactic. Give the explicit argument,
  `rewrite (foo _)` or `apply (foo p)`, which resolves the instance
  (`rewrite !(foo _)` still rewrites at several `p`); where the
  instance is missing, give the declaration its own `` `{Funext} ``
  (2026-11-20).
- "Unexpected explicit argument" at a named argument
  `(IsMeasurableMap0 := ...)`, or "The term ... has type
  "IsMeasurableMap ... -> ..." while it is expected to have type
  "?y = ?z"", at a call written `(foo g h) phi`: the parentheses close
  the application, so the instance binder after `phi` is neither
  inserted nor reachable by name. Write `foo g h phi` (2026-11-19).
- An instance that takes a non-class binder (`hg`, `hrho`,
  `hs : forall k x, F k ...`) as an explicit argument, so that search no
  longer finds it: "Could not find an instance for "IsMeasurableMap
  ..."" after a `Local Instance`; "The following term contains
  unresolved implicit arguments" at a `Definition` whose body leaves the
  instance as `_`; or "UNDEFINED EVARS" listing every class argument of
  a statement when one instance in it comes from a `Global Instance`
  taking such binders. In a proof, `pose proof (inst hg).` before the
  step; in a term, `let i := inst hg in ...`; in a statement, give that
  one instance by name, `(IsLp0 := islp_noise mb hb0 hb1 n)`, and the
  rest resolve. A binder whose type is a class needs nothing
  (2026-11-19).
- "Attempt to save an incomplete proof (the proof term is not
  complete)" at `Qed`, or `cring_paths` failing with "The term "1" has
  type `List.cons ... = List.cons ...`", after `refine (tr (g k; ...))`
  or `refine (g he; ...)` where `g` binds a class binder
  (`` `{IsMeasure0 : !IsMeasure mu} ``): the instance is left a shelved
  evar, and two copies of `g he x` differ in it. Give it by name,
  `lpf_neg_part (IsMeasure0 := IsMeasure0) k` (2026-11-19).
- `clear - h1 h2` or a bare `clear.` before `linarith` over `R`: it
  clears `lem` and `ua`, and `linarith` then finds no
  `IsOrderedField R`, or the `cring_paths` after it runs out of memory.
  Keep them, `clear - lem ua h1 h2`. A lemma takes a section variable
  only if its proof term uses it (2026-11-18).
- "ua is already used" (or "lem is already used"): a proof names a
  hypothesis `lem` or `ua` that the section already binds. Rename it,
  `hua` (2026-11-18).
- `rewrite <- (fsum_zero (X := X))` before `fsum_le` fails with "Could
  not find an instance for ... `Operations.Plus R`,
  `IsCommutativeMonoid0`": the rewrite leaves the sum's instances to
  search, which does not find them for the cuts. `apply fsum_nonneg`
  states it at once (2026-11-18).
- "Could not find an instance for "HasTrChoice 0 nat"" for `tonelli_r`
  though `` `{HasTrChoice 0 nat} `` is in the context (its universe
  differs): give it, `(HasTrChoice0 := HasTrChoice0)`, and `pose proof`
  the `IsMeasure` instances first. `exact` of a lemma whose predicate
  lives at the universe of `Rle` fails ("Unable to unify "H (preimage g
  (ray_e t))""): `refine (transport is_measurable _ h)` and
  `path_subset` (2026-11-18).
- In a section over `` `{ExcludedMiddle} `{Univalence} ``: `#[export]
  Hint` fails with "This command does not support the export attribute
  in sections", an `Ltac` defined there is gone after `End` ("The
  reference ... was not found"), and a file-level `#[local] Existing
  Instance` inside it is lost where the section closes: close the
  section around them, and put the instance before it. A `Hint Resolve`
  of a lemma taking the two hypotheses is dropped by `auto` ("No
  applicable tactic"), since its conclusion does not determine them:
  write `Hint Extern 1 (<conclusion pattern>) => simple apply <lemma>`
  (2026-11-18).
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
- Removing a section's `` `{Funext} `` because its declarations bind
  `ua`: "Could not find an instance for "Finite DecRule"", "Funext", or
  "Cannot infer the implicit parameter DecidablePaths of dec_paths" at a
  declaration that binds no `ua` (often through `finite_forall` or the
  decidable paths of a finite type): give it its own `` `{Funext} ``,
  and move a `Context` hypothesis that needs it onto the declarations
  that use it. "UNDEFINED EVARS: ?X == [...] |- Funext] (parameter H of
  closed)" at the `Context` itself, a hypothesis's type needing
  `Funext`: when every declaration binds `ua`, move
  `` `{ua : Univalence} `` into the `Context` ahead of the hypothesis
  and drop it from the declarations. A sed over binders leaves trailing
  spaces that `check_standards` fails on (2026-11-20).
- No error, but a statement that took only `Funext` now takes
  `Univalence`, after removing `` `{Funext} `` from a section whose
  `Context` (or a second `Context` partway through) binds
  `` `{ua : Univalence} ``: the declaration draws `Funext` from `ua`. The
  build cannot see it; compare which declarations' `About` names
  `Univalence` before and after, and give each such one its own
  `` `{Funext} ``, or end the section at the second `Context` and open
  another (2026-11-20).
