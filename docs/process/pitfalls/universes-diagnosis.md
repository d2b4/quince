# Pitfalls: Universes: diagnosis and sections

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

## Diagnosis

- "Unable to unify" or "The term X has type T while it is expected to have
  type T", on two terms that print alike, with no "Universe inconsistency";
  "Could not find an instance" with the instance in context; "typing error
  while applying ring". The levels clash. Put the attempt in a scratch file
  with `Set Printing Universes`, `Print` the two lemmas, match the printed
  instances position by position and search the constraints after `|=` for a
  cycle. To find the culprit, abstract one argument at a time as a `fun`
  binder in a `pose proof`. Filter errors through a regex removing `@{...}`:
  they run to 60,000 characters. Keeping universes flexible with `Definition
  ... := ltac:(...)` did not help. Then look below for where the levels were
  fixed (2026-11-05).

## Where a statement is written fixes its levels

- A hypothesis in a section `Context`, "Unable to unify" between terms that
  print alike, or "Cannot enforce Set = …": a `Context` fixes its universes
  rigidly for the whole section, as `IsCofArchimedean F` does (every lemma of
  `Q`'s order then fails), and a class quantifying over rings, as `IsIntegers
  Z`, fixes the ring's universe as one of its own (`IsRing` is not cumulative
  with `Int`'s in `Set`, so mapping a model into `Int` and into itself needs
  `Z : Set`). Each lemma's constraints stay with it, so two lemmas can check
  and a third using both fail, with an inconsistency or a hang in instance
  search, and one `Qed` can break a later lemma. A statement that drops a
  section variable has its universes minimised against the rigid ones, so an
  instance declared in the section is not found. Take the hypothesis as an
  argument of each lemma, and state theorems after `End`. Give instances by
  name to see an inconsistency in place of a timeout (2026-11-05).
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
- A lemma whose statement is a `prod` of an integrable and an integral
  statement ties their levels together and clashes where either alone is
  fine: state two lemmas. Forcing one instance with `(mu := circle_measure)`
  hung the build at 300 s. Some lemmas cannot have their two sides at one
  level at all: `integral_reflect` orders position 4 of its two
  `integral@{...}` instances strictly, so `v = - v` from a reflection fails
  with "has type T while expected T" when `v` is one integral, however the
  lemma is arranged. Compute on the two halves instead, as
  `even_square_integral` does through `lebesgue_riemann`; to raise an
  `IsIntegrable` a level, reflect twice (`integrable_circle_lift`)
  (2026-11-06).

## Particular statements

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
- `rind_out`, "no subterm matching `rind@{_ Set}`", on a `~ (tau x <= n)`
  from `dec` or `gt_iff_not_leq`, which is `not@{Set}`: `stop_le` and
  `stop_gt` take propositions above `Set`. Decide the event, `dec (stop_le
  tau n x)` (2026-10-21).
- `exact (p @ ap _ q @ r^)` over declarations with dozens of universe
  variables, failing on instances of `cpsh_mor` and `gp_t`: build it by
  `refine (p @ _)`, `refine (ap _ q @ _)`, `exact r^`. Likewise rewrite with
  `psh_pi_restr_value` before `apply elv_inj` (2026-10-29).
- `top_sup`, "Could not find an instance for \"Sup X\"", though `bot_sup`
  and `sup` work: `top_sup` is `sup idmap`, indexed by `X` itself, and a
  `Sup` built from a union of predicates (subgroups, say) takes only index
  types in the predicates' universe, below `X`'s. State the top element
  directly instead (2026-11-14).
- A constant built as `(fun _ => Unit; _)`, "Cannot enforce Set = …" where
  a constant of a polymorphic type is expected: its predicate is in `Set`,
  so it cannot share a polymorphic structure with another constant. Find
  the fixed universe with `Set Printing Universes. About <name>.` and write
  `(Unit : Type)` in the definition (2026-11-14).

## The cuts

- `Monomorphic Definition R : Type := Cut.`, then "Cannot enforce Set =
  R.u19" (or `R.u15`) at `mult_cut`, `cuts_model` or `complete_field_lub`:
  the fresh universes of a monomorphic definition are strictly above
  `Set`, and the cuts' structure and least upper bound need their
  predicates' universes to be `Set`. Give the instance explicitly,
  `Cut@{Set ... Set}` with every level `Set`, as Reals/Dedekind does;
  `Print Cut` under `Set Printing Universes` lists the levels, but never
  `About cuts_model` there, which prints over 1,500. The operations
  have hundreds of universe parameters each (`plus_cut` 455, `cut_inv`
  1,789); polymorphic, they fail under a section `Context` over `R`
  ("Cannot enforce Set = ..." between two `R_le@{...}`), and defined
  apart as monomorphic they fail against the structure ("cannot unify
  mult_cut and R_mult"). Define the structure first, monomorphic, and
  read each operation off its type with `context [...]`, as
  Reals/Dedekind's `structure_operation` does (2026-11-18).
- "The term "il" has type "IsLp@{...} lebesgue@{... R_cut_lt.u0 ...}"
  while it is expected to have type "IsLp@{...} lebesgue@{... bound.u2 _
  bound.u2}"", or "Cannot enforce completeness.u0 = R_cut_lt.u0": a
  monomorphic constant pins a universe of every statement that uses it
  at its one global level, and two global levels do not unify; a
  constraint between them does not help. The sign is a named global
  level (`bound.u2`, `R_cut_lt.u0`) in a statement, seen by `Set Printing
  Universes. About <name>.` in a scratch file. The fix is to make the
  pinning constant `#[universes(polymorphic)]`, with a proof a `Lemma ...
  Qed` so its universes stay private, as `bound` and `completeness` in
  Reals/Completeness are; a lemma made polymorphic in a monomorphic file
  while the pin stays did not help. Where the pinned lemma only rewrites,
  use the lemma it was proved from, whose universes are still free at the
  call (`integral_piece_cv` calls `lebesgue_riemann`, not
  `lebesgue_riemann_sym`). Likewise an instance in the context can be
  passed over by search (`HasTrChoice 0 nat`, `IsMeasure lebesgue`): give
  it by name or `pose proof` it; and `ltac:(assumption)` can fail where
  `linarith` finds the hypothesis (2026-11-18).
- "Cannot enforce Set = ... because Set < R_cut_structure.u774 <= ..."
  when a cuts' structure (`isconstructivereals_cut`,
  `isconstructiveorderedfield_cut`) is asked for at `R` with `R`'s `<`
  (`R_cut_lt`, `Rlt`) or `≤`: those live above `Set`, and the cuts' proof
  ties the order's universe to the cut's, which is `Set` at `R`. No
  transport along a path of relations helps. Instantiate the cuts'
  structure at `R` with the cuts' own relations (`lt_cut`, `le_cut`, ...)
  and carry it to `R`'s by Numbers/ConstructiveTransfer, as
  Reals/ConstructiveStructure does. An agreement lemma whose statement
  names a cut operation at `R` (`cut_recip_Rinv`) gets its universes
  fixed against `R`'s, and `exact` of it then fails with "cannot unify
  cut_recip x a and recip_cut x a". Prove that goal inline, or state the
  lemma over `R` alone (2026-11-20).

## Slow sections

- A build that hangs on a `Definition` line, `Check` taking 50 to 120 s or
  more, or each lemma of a section taking 20 s or more: section variables
  and `Let`s with many universe parameters are elaborated again for every
  declaration. Over presheaves, sieves, `glue_ty w`, `psh_partial_ty`,
  `line_ty` or `ungl w`, the `Context` variables take 0.02 to 0.5 s as
  binders of each declaration; a glued term held as a `Context` variable,
  as `(z₂ : GlueTy P (cwf_ext G x z)) (t : GTm (cwf_ext G x z) z₂)`, made
  one ascription take 17 s that took 5 ms with every variable bound by
  `fun`. Make the variables (`{Γ} {φ} {T}`, `w`, `K`, `E`, even `{Γ Δ :
  Psh}`, `m`, `z`, `z₂`, `t`) binders of each declaration, typed as the
  definitions they feed use them (`cwf_glue_ext P x z`); a file went from
  110 s to 2 s. If they must stay, declare `w` and every variable whose
  type mentions `glue_ty w` in one `Context` command. A section `Let`
  whose body mentions `lintegral` (about forty universe parameters) has
  the same cost: use a `Local Notation` (2026-11-16).
- A statement that checks for 20 to 130 s although each of its parts checks
  in milliseconds: it names two lemmas whose universes cannot share one
  instance of a large transparent constant, so the checker unfolds it, as
  `transport _ (glue_sig_subst ...) (tm_subst m (glue_sig_pair ...))`
  unfolded the glued Σ-type `glue_sig_ty` (38 universe parameters); a path
  in a section `Context` did the same. Time each piece with `Time Check` in
  a rocq-mcp state, and `rocq compile -time` on a copy outside the
  repository to find the sentence. State the lemma for any path of the
  types (they form a set), as a binder of the lemma, and pass the
  particular path where the lemma is used (2026-11-15).

## Moving section binders onto declarations

- **Reading which section hypotheses a declaration took, from `About`.**
  A hypothesis the statement uses prints as a binder and one only the proof
  uses as an arrow, in one line: `forall {lem : ExcludedMiddle}, Univalence ->
  forall u : R, ...`. A script that reads the leading binders stops at the
  comma and misses `ua`; the rebuilt file then fails in that proof, here at
  `cring_paths` with "The term "1" has type "?a = ?a" while it is expected to
  have type "Ring.IsCommutativeRing Cuts.Cut"". Read them from the first
  `{...}` group of the `Arguments` line, which names both; ask `About` with
  enough lines (`--lines 60`) that the line is printed (2026-11-19).
- **Anonymous binders renamed.** An anonymous generalized binder such as
  `` Context {X : Type} `{IsSigmaAlgebra X} `` binds two variables, `H :
  Measurable X` (generalized from the class's parameter) and `H0 :
  IsSigmaAlgebra X`, and anonymous section variables are named `H`, `H0`,
  ... while a declaration's own anonymous binders are named after their
  class (`IsMeasurableMap0`). Copied onto a declaration, such a binder gives
  `About` other names (`{H0 H}` for `{H H0}`), or an extra argument when the
  declaration had taken only the parameter (`lf_sum` gained `{H : Open
  M}`), and a caller's `(H := ...)` breaks. Name each generated variable as
  `About`'s `Arguments` line names it, with the type `About` prints for it,
  and mark the class binder `!` so it generalizes nothing more:
  `` {H : Measurable X} `{H0 : !IsSigmaAlgebra X} ``; a `` `{!IsMeasure mu} ``
  section variable is named after its class, `` `{IsMeasure0 : !IsMeasure
  mu} ``. Compare `About` before and after (2026-11-19).
- **A file downstream breaks**, with "Unable to unify lintegral@{...}" or
  "Cannot enforce", after a file whose section binders moved onto its
  declarations compiled: outside the section a level the section bound is
  minimized, to the global `Dedekind.Rle.u0` for a binder whose type names
  `ennreal`, so the declarations come out with fewer universes. Moving the
  `Context`s of `Measure/` broke `Fourier/PlancherelL2` (`l1_l2_dense`) and
  `Probability/QuotientDensity` (`swap_quotient`), and moving
  `Differential/DiffeoOpen`'s `` `{!IsC1DiffeoOn ...} `` broke
  `integral_diffeo`'s callers. Build the file's importers, or the whole
  library, before landing (2026-11-19).
