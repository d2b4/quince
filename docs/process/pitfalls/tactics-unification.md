# Pitfalls: Other tactics: arguments, names and unification

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- "Syntax error: [simple_intropattern] expected" at `pose proof (...) as o`,
  or "Syntax error: [identref] expected after 'Section'" at `Section
  Theorem.`: the name is a notation (`o` is composition) or a keyword. Pick
  another name, as `Main` for a section (2026-11-06).
- "Syntax error: illegal begin of vernac" in the line after a comment
  holding `ins₀*)`: the `*)` closes the comment. Write no `*` directly
  before `)` in a comment (2026-11-05).
- `inner_norm_triangle _ _` or `rewrite inner_norm_zero`, "has type forall
  v : ?V" or "2 goals are focused": the lemmas of `Topology/InnerNorm` take
  the inner product first. Write `inner_norm_triangle dot _ _`,
  `inner_norm_zero dot`, `inner_norm_zero_eq dot _ h`, `inner_norm_nonneg
  dot v` (2026-11-07).
- `rewrite <- e` with `e : ... = 0`, then "Found no subterm matching" at a
  later step: the rewrite replaced every `0` in the goal, the point `x := 0`
  of an `Un_cv (fun N => f N 0) 0` included. Use `transport (Un_cv _) e`
  (2026-11-06).
- `Empty_rec (n e)` in a term such as `(0; fun n => Empty_rec (n e))`, "The
  term ... `n : z = p -> Type`": the first argument was taken as the result
  type. Use tactics: `exists 0. intro n. destruct (n e).` (2026-11-06).
- "Unable to unify" against a smooth function `(F; h)` after `pose proof`: a
  proof made by `pose proof` is opaque, so the pair built from it is not
  convertible to the one in the statement. Bind such proofs with `set`
  (2026-11-05).
- "H is already used", "u is already used", or "Error: H already exists" at
  a `Context (H : ...)`: a section variable's name may not be reused by
  `destruct ... as`, `pose proof ... as`, `intros`, a `Lemma` binder or a
  later `Context` binder (a `Definition` and `fun` shadow silently), and an
  anonymous `` `{Funext} `` or `` `{ExcludedMiddle} `` is named `H`. Pick
  section names no proof binds. The partial-setoid files of `Logic/` name
  the terminal object `z`, so write `{z0 : C}` there (2026-11-05).
- A positional `@`-application off by one, or a type mismatch at the next
  argument: a section variable or generalized instance binder is an
  argument only if the statement or proof uses it, so `@hinterp` takes no
  `Le`, and a section over `{u : Bool} `{Univalence}` adds an argument to
  every `@name _ X`. Read the arguments with `About` first; a review's claim
  that a lemma needs `Funext` should be checked the same way (2026-10-31).
- Passing an instance by name, the error listing the possible names: use
  the generated binder name of a `!Class` binder, `IsMultilinear0`,
  `IsMultilinear1`, not `H1` (2026-11-05).
- A section variable `Context {rx : forall {a b : C}, hom a b -> P b -> P
  a}` loses the implicit binders, "`f` has type `hom a b` while it is
  expected to have type `cat_ob C`": bind `rx0 : forall a b : C, ...` and
  `Local Notation rx := (rx0 _ _)` (2026-10-30).
- `srefine` leaving goals for `Univalence` or `PropResizing` ahead of
  upstream's bullets, in a port that splits an upstream section over several
  files: the section's `Context` classes become implicit arguments of the
  earlier files' definitions. Close them first, as `1-4: exact _`. Upstream's
  universe annotations `@{}` carry over when each file redeclares the section's
  universes (2026-10-23).
- "Cannot infer the implicit parameter Γ of IsNaturalEl" at `(x : GenEl
  (cube (S n)))` in a `Context`, "Cannot infer the implicit parameter n of
  tr" at `pose (h := (p; tr x) : w ≤ v)`, "expected to have type PFam ?A
  ...", or the same type twice with `?A` in the second: an implicit argument
  is not inferred through a definition unfolding to its type, and a context
  binder or a cast is elaborated alone. Give it by name, `GenEl (Γ := Γ) _`,
  `PAgree (A := A) t b`, or write the pair as `exist (fun p => ...) p (tr x)`
  (2026-10-30).
- A `match` pattern, "expected to be applied to N arguments", or "false has
  type Bool while it is expected to have type RCtx" in a mutual inductive
  over `Context {u : Bool}`: a constructor of an indexed inductive takes
  every argument after the parameters, implicit or not (`g3_ax _ _ _ _ _`,
  `ce_trans _ _ _ d1 d2`, `@mu_prj _ q`), and an implicit section variable is
  implicit on the families too. Recursive calls of a `Fixpoint` with `{...}`
  binders may omit them; outside, pass `@sound_ctx`. For the families,
  `Arguments CtxEqU u _ _ : clear implicits.`, then `@ce_sym false`
  (2026-10-31).
- `{| ... |}` or `@Build_...` failing on a record over a category and a
  family, as `GenericPredicate`, "`hom Γ ?S`" against "`?X -> ?H`", or a
  compile killed (status 137, `Command got signal KILL` from dune) at
  `Build_IsModuleHom _ _ _ _ _ _ f p q`: a field is typed before the
  parameters are known, or a miscounted underscore puts `f` in an instance
  argument, where unification runs out of memory instead of failing. Build
  it with `snapply Build_GenericPredicate` (`Build_IsModuleHom`) and one
  `exact` or bullet per field, as `Functionals.evaluation_map` does. But
  when the arguments given to the constructor mention `cat_id`, as in
  `snapply (Build_RelMonad C D J ob e b)`, `snapply` leaves the instance
  goals (`CatId E`, `IsEquiv ...`) first and the bullets meant for the
  laws fail ("c is already used"); there use `refine (Build_RelMonad ... _
  _ _)`, which resolves the instances (2026-11-15).
- A `refine`, `exact` or `pose proof` not finishing (45 s, 90 s, the
  server restarting), "Stack overflow", or running out of memory (status
  137), where unification meets a large term: a hypothesis `hω : ~ E δ ω`
  whose `E` unfolds to the lemma's event, `refine (L … _ _ …)^` through a
  large unfolded definition, a lemma's proof term inline in `refine
  (transport (fun w => 0 ≤ w) _ (lemma ...))`, a `path_contr` with both
  endpoints as holes in `refine (p @ _ @ q)`, `pb_lift_pr1 P _ _ _` with a
  local lemma, a hole against a characteristic map, as in `omega_and φ ψ`.
  Restate the hypothesis in the lemma's form (`assert (hω' : ~ <event> ω)
  by exact hω`); state the step as a lemma over variable inputs, or keep the
  application in one definition and refer to the constant; `pose proof` the
  lemma and `generalize` its term; give one endpoint; `unfold` the
  composites first; close the `ap` step separately (2026-11-06).
- A `refine` or `exact` hole for `?P` solved with the wrong value or
  family (`pdef_pret _` by the last value in scope, `ap _ p` picking a
  tuple, `transport_pp` picking `trunctype_type`, a side function `s := fun
  _ _ => e` from a goal already evaluated at a point), or "cannot satisfy
  constraint" at `(_; (h1, (h2, h3)))` when the components give the value
  only up to unfolding. Give the value or family, as the pair's first
  component (2026-10-29).
- `ap (fun z => cat_comp z m) p` or `ap (fun c => c.1 m g h) e`: "Unable
  to satisfy the following constraints: ?CatId0 : CatId C", a failure
  where a type is only convertible, or, as the second step of a path
  chain such as `sg_assoc y (npow x n) (npow y n)` over `Mult A`, "Stack
  overflow" or a server timeout. The lambda's domain is inferred, and
  unification neither finds the category's instances nor unfolds. Bind
  the variable at its type, `fun z : hom _ a => cat_comp z m`, name the
  operation (`sg_assoc (op := mult) ...`), or use a lemma such as
  `pfam_ap_value` (2026-11-16).
- A lemma `d / Q_two < d`, or a `transport` of `Q_mid_lt_r`, failing on two
  instances of `Q_two`: `pose proof (Q_mid_lt_r 0 d p)` then `unfold
  Q_mid`, and leave a `Qpos` a variable (2026-10-21).
- `conn_pointed_type` with `point BG` for `BG` built by `[T, (pt; tr 1)]`:
  the last goal `pt.1 = x` is unprovable. Pass `(point X; tr idpath)`
  (2026-10-22).
- "Unable to unify" on `fcard` terms that print alike, or a `rewrite`
  timing out: two `Finite` instances on one type. Bridge with `ap (fun fY
  => @fcard _ fY) (path_ishprop _ _)`, or `fcard_equiv' equiv_idmap`,
  infer a corollary's type, or give a section only `Univalence` so every
  `Funext` comes from it (2026-10-31).
- A record field named `top` or `bot` declares the lattice operations
  again, which `check_standards` rejects: prefix them (2026-10-22).
- "`inl 1` has type `(?a = ?a) + ?B`" at `exact (nd_ax (inl idpath))` or a
  bare `inl`/`inr` for `InList`: `InList` does not unfold at an unknown
  list. Use `inlist_here _ _`, `inlist_there b h`, and in natural deduction
  `nd_h1` to `nd_h3` and `nd_hyp` from `Logic/NdNegation` (2026-10-30).
- "The term \"matrix_apply E' w\" has type \"@fvec F n\" while it is expected to have type
  \"@fvec (Fin ?n -> F) n\"": a binder `(P : fvec n -> Type)` leaves the ring implicit,
  and a lemma generic in the carrier `M` (`Dimension.is_basis` since row (c)) lets
  instance search solve `Scalar F (fvec ?R n)` with the pointwise instance first. Write
  `fvec (R := F) n` in the binder (2026-11-14).
- "Could not find an instance for \"IsHProp (v = 0)\"" or "\"IsHProp
  (IsModuleHom phi)\"" over a general module `M`: Quince's modules are not
  sets, so `strip_truncations` cannot reach a path in `M`, and
  `ModuleHom.ishprop_ismodulehom` needs `IsLeftModule R M` for the domain.
  Add `` `{IsHSet M} `` to that lemma only, or `` `{!IsLeftModule R M} ``.
  With `phi : functionals M`, `modulehom_plus phi.1` finds no instance: pass `(IsModuleHom := phi.2)` (2026-11-14).
- `pi_ty P Δ X Y` outside `TypeTheory/CwFPi`: "The term "Δ" has type
  "cat_ob C" while it is expected to have type "trunctype_type (Ty ?Γ)"";
  and `pi_lam_equiv P ...`: "The term "P" has type "PiStr M" while it is
  expected to have type "CwF ?C0"". The file's `Arguments` make the
  context implicit in `pi_ty`, `pi_lam` and `pi_app` (`pi_ty P A B`,
  `pi_lam P b`), while the other fields and lemmas take the cwf first
  and the context explicitly (`pi_lam_equiv M P Γ A B`,
  `pi_ty_subst M P Γ Δ s A B`, `pi_unlam M P c`) (2026-11-15).
- `change (iso_mor i).1 with (cat_comp a.1 (cat_comp b.1 c.1))`, or a
  `refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (_ : _ = X) @ ...)`
  whose `X` names large composites (`pm_theta (cm_pseudo_data F) γ A`,
  `pi_tm_map` terms), running past the 30 s limit of the rocq MCP server:
  the conversion check unfolds the components. `unfold` the definition and
  `cbn [iso_mor iso_comp pr1]`, then `refine (ap (fun w => cat_comp w _)
  (idpath : _ = cat_comp a.1 (cat_comp b.1 c.1)) @ _)`; or `set` the large
  subterms (`set (L := (pi_tm_map N Q' _ _ _).1)`), `assert` the
  intermediate equation and `rewrite` with it. Each step then checks in
  milliseconds (2026-11-16).
- A sort (or other index) given as `tt` to a constructor whose
  signature argument is implicit fails with "The term "tt" has type
  "Unit" while it is expected to have type "ss_sort ?Sg"", even under a
  type ascription naming the signature: the index is elaborated before
  the expected type fixes `?Sg`. Name the index once with its type
  (`Definition pm_sort : ss_sort pointed_magma_rsig := tt`) and use the
  name (`Logic/SortedRegularSyntax`, 2026-11-16).
- Lemmas over a `pose`d arrow-category object (`pose (x := (a; (b; f)))`)
  give hypotheses typed by `x.2.1` that later `(b; S)` pairs cannot be
  checked against `sub_total C`; write the term without `pose`, with
  the object spelled out (`Logic/SubobjectReflection`, 2026-11-16).
- Over a product of objects computed by a `Fixpoint` (`ctx_ob Γ`,
  `famprod A`), `exact (assoc _ _ _ @ ap (fun w => cat_comp w _)
  (term_unique tz _ _))`, `refine (assoc _ _ _ @ ap (...) _ @ assoc' _ _ _)`
  and `ctx_proj_irr M _ _ _ _` (an index `fst ?x` against `X`) ran until
  the compile was killed for memory, with no error; `apply` of a lemma
  whose arrow is `pbpr1` against `ctx_ob ?Δ` fails to unify. Give the
  arrows and indices explicitly (`assoc ρ _ _`, `term_unique tz
  (cat_comp ρ (term_mor tz _)) (term_mor tz _)`, `ctx_proj_irr M Γ (X, i)
  _ _`), split a chain into `refine (assoc _ _ _ @ _ @ (assoc _ _ _)^)`
  then `apply (ap ...)`, and `refine` the lemma with its contexts named
  (`Logic/SortedSubstitution`, `SortedSoundness`, 2026-11-16).
- A wrapper `path_X_hom {a b} {f g : X_hom a b} (e : f.1 = g.1) : f = g`
  around `path_sigma_hprop` fails to unify, with `exact` or `apply`, when
  the goal's hom type is a category's `hom` or has been unfolded by
  `srefine`/`Quotient_rec` ("?f.1 = ?g.1", "Unable to unify @paths
  (X_hom ...)"). Use `refine (path_sigma_hprop _ _ _)` and then prove the
  first components equal (`Logic/RegularClassCat`, 2026-11-16).
- "Unable to unify" between two identical-looking `fold_range` terms, or
  "The term "1" has type "c ?a 0 = c ?a 0"", at a lemma applied to
  `idpath` for a hypothesis `c g 0 = 0` on formal power series: `idpath`
  is elaborated before `g` is known, or with `g` the series `0`. Name `g`
  in the application, or write `rewrite (lemma f 0); [| reflexivity]`
  (`AnalyticCombinatorics/FpsExpLaws`, 2026-11-17).
- A compile killed with status 137, or a `Timeout`, at a `refine` over
  `R` once `R` is the cuts of Reals/Dedekind, where the axioms of
  Reals/Axioms gave an instant answer: an elaboration whose first
  unification fails goes on unfolding the cut operations, which the
  axioms could not. `refine (transport (fun w => Un_cv _ w) _
  (CV_scal (/ h) _ 0 Un_cv_inv_INR))` in Analysis/PowLimit did; it
  passes with the path's type given, `(_ : / h * 0 = 0)`, or with the
  argument first named by `pose proof ... as W`. Likewise give a
  function that `refine` would infer (`Un_cv_squeeze ... (fun n => pow a
  (S n)) ...`). Find the step with truncated copies under a memory cap
  (2026-11-18).
- "ua is already used" at `destruct ... as [au | ua]` in a file whose
  statements sit in a section with `` Context `{lem : ExcludedMiddle}
  `{ua : Univalence} ``: the section's names are taken; rename the
  pattern variable (Analysis/Primitive, 2026-11-18).
- A file over the cuts of Reals/Dedekind whose tactics all run but whose
  `Qed` runs out of memory: the kernel's conversion unfolded a cut
  operation before the definition that would have closed it (`Rplus`
  before `INR` in `1 + INR j` against `INR (S j)`). Reals/Dedekind's
  `Strategy 1000` on the operations makes them unfold last. To find
  such a `Qed`, compile copies cut at a step and ended with
  `all: admit. Admitted.`, which skip the kernel: when every one passes,
  the `Qed` is the culprit (Analysis/GeometricInterpolation,
  2026-11-18).
- A `refine (transport (fun r => _ ≤ Rabs r) _ (lemma ...))` that runs
  out of memory on the cuts of Reals/Dedekind: the lemma's type was
  `Rdist a b ≤ Rdist c d`, and unifying it with the goal's `Rabs` unfolded
  the cut operations. `pose proof` the lemma, `unfold Rdist` in it,
  rewrite the argument with an `assert` proved by `cring_paths`, and
  `exact` it (Differential/StokesBoxOn, 2026-11-18).
- `refine (transport (fun u => Un_cv u _) (path_forall _ _ (fun n => _))
  (lemma ...))` failed on the cuts with "Unable to unify "?Goal n" with
  ..." (an unfolded `integral`) once the lemma's hypotheses were bound
  per theorem rather than by the section, which changed their order:
  `pose proof (lemma ...) as h. refine (transport (fun u => Un_cv u _) _
  h). apply path_forall; intros n.` (Fourier/Inversion). A `refine` whose
  `path_forall _ _ _` and lemma argument `_` were both left to
  unification overflowed the stack on the cuts; giving both functions
  explicitly fixed it (Fourier/Transform, 2026-11-18).
- `apply fsum_nonneg` (any lemma whose statement reaches an instance of
  `R` through a projection of an instance argument, here `fsum`'s monoid
  through `ordered_ring_ring ?H`) fails with "Unable to unify "?H4 0
  (fsum ?M)" with "(Rlt 0 ... + (0 = ...))"" when the term's instance
  does not unfold to that projection: unification solves `?H` only by
  unfolding the term's instance to `ordered_ring_ring R_ordered_ring`.
  `Reals/Dedekind` keeps each instance of `R` defined as a projection of
  the one above it (`R_ring := ordered_ring_ring R_ordered_ring`, ...)
  for this reason; where a chain cannot (the constructive
  `R_strict_ordered_ring` is not a projection of the classical
  `R_ordered_field`), give the instance by name:
  `apply (fsum_nonneg (H5 := R_ordered_ring))`
  (Probability/PairAverage, 2026-11-18).
- "The term "j" has type "nat" while it is expected to have type
  "IsIntegrable ..."" at `(index_cv hm) hlaw j x`: a maximal implicit
  binder after `hlaw` is inserted only when the whole application is
  written at once; the parenthesised head `(index_cv hm)` stops it, so
  the next explicit argument lands on the instance. Write
  `index_cv hm hlaw j x` (Probability/EtemadiNonneg, 2026-11-19,
  step (50)).
- "The term "G" has type "X -> R" while it is expected to have type
  "ExcludedMiddle"" at a caller's `Build_LinfFun mu G iG`: a `Record`
  declared inside a section with its own binders,
  ``Record LinfFun `{lem : ExcludedMiddle} `{ua : Univalence} := ...``,
  gets those parameters explicit in its constructor, both inside the
  section and after it closes, and an `Arguments` inside the section is
  lost when it closes. Give `Arguments Build_LinfFun {lem ua} ...` inside
  the section for its own uses and the full one,
  `Arguments Build_LinfFun {X H} mu {lem ua} linf_fun linf_fun_islinf.`,
  after `End` (Measure/LinfSpace, 2026-11-19).
