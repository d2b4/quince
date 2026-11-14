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
  section names no proof binds (2026-11-05).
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
- "Cannot infer the implicit parameter Γ of IsNaturalEl" at `(x : GenEl
  (cube (S n)))` in a `Context`, or "expected to have type PFam ?A ...", or
  the same type twice with `?A` in the second: a context binder is
  elaborated alone, and an implicit argument is not inferred through a
  definition unfolding to its type. Give it by name, `GenEl (Γ := Γ) _`,
  `PAgree (A := A) t b` (2026-10-29).
- "Cannot infer the implicit parameter n of tr" at `pose (h := (p; tr x) : w
  ≤ v)`: the cast does not unfold `≤`. Write `exist (fun p => ...) p (tr x)`
  (2026-10-30).
- A `match` pattern, "expected to be applied to N arguments": a constructor
  of an indexed inductive takes every argument after the parameters,
  implicit or not, `g3_ax _ _ _ _ _`, `ce_trans _ _ _ d1 d2`, `@mu_prj _ q`.
  Recursive calls of a `Fixpoint` with `{...}` binders may omit them;
  outside, pass `@sound_ctx` (2026-10-31).
- "false has type Bool while it is expected to have type RCtx" in a mutual
  inductive over `Context {u : Bool}`: `u` is implicit on families too.
  `Arguments CtxEqU u _ _ : clear implicits.`, then `@ce_sym false`
  (2026-10-28).
- `{| ... |}` or `@Build_...` failing on a record over a category and a
  family, as `GenericPredicate`, "`hom Γ ?S`" against "`?X -> ?H`": the
  field is typed before the parameters are known. `snapply
  Build_GenericPredicate` with one `exact` per field (2026-10-30).
- `pose proof (lemma ... ω hω ...)` not finishing in 45 s, `hω : ~ E δ ω`
  with `E` unfolding to the lemma's event: `assert (hω' : ~ <the lemma's
  event> ω) by exact hω`, then pass it (2026-10-24).
- `refine (L … _ _ …)^` or a long `exact` through a large unfolded
  definition, past 90 s or restarting the server: state the step as a lemma
  over variable inputs with every argument given, or keep the application
  in one definition and refer to the constant; holes fixed by the value
  lemmas are fast, every input written out is slow (2026-10-29).
- "Stack overflow", or running out of memory (status 137), at a `refine`
  whose holes unify against large terms: a lemma's proof term given inline
  in `refine (transport (fun w => 0 ≤ w) _ (lemma ...))`, a `path_contr`
  with both endpoints as holes in `refine (p @ _ @ q)`, `pb_lift_pr1 P _ _
  _` with a local lemma, a hole unified against a characteristic map, as in
  `omega_and φ ψ`. `pose proof` the lemma and `generalize` its term to a
  variable, give one endpoint, name the equation, `unfold` the composites
  first, or close the `ap` step separately (2026-11-06).
- A `refine` or `exact` hole for `?P` solved with the wrong value or
  family: `pdef_pret _` by the last value in scope, `ap _ p` picking a
  tuple, `transport_pp` picking `trunctype_type`, a side function `s := fun
  _ _ => e` from a goal already evaluated at a point. Give the value or
  family (2026-10-29).
- "cannot satisfy constraint" at `(_; (h1, (h2, h3)))`, when the components
  give the value up to unfolding: write the value as the first component
  (2026-10-28).
- `ap (fun c => c.1 m g h) e`, or a `pagree_join`, failing when a type is
  only convertible: the lambda's domain is inferred, and unification does
  not unfold. Use a lemma, as `pfam_ap_value`, or apply to points, `intros
  m f h h'; exact (...)` (2026-10-29).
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
- "Could not find an instance for \"IsHProp (v = 0)\"" over a general module `M`:
  Quince's modules are not sets, so `strip_truncations` cannot reach a path in `M`;
  add `` `{IsHSet M} `` to that lemma only (2026-11-14).
- A compile killed (status 137, `Command got signal KILL` from dune) at a term
  `Build_IsModuleHom _ _ _ _ _ _ f p q`: the count of underscores was wrong, so
  `f` landed in an instance argument and unification ran out of memory instead of
  failing. Build the instance with `snapply Build_IsModuleHom` and one bullet per
  law, as `Functionals.evaluation_map` does (2026-11-14).
- "Could not find an instance for \"IsHProp (IsModuleHom phi)\"" over a general
  module: `LinearMap.ishprop_ismodulehom` needs `IsLeftModule R M` for the domain;
  add `` `{!IsLeftModule R M} `` and import `LinearMap`. With `phi : functionals M`,
  `modulehom_plus phi.1` finds no instance: pass `(IsModuleHom := phi.2)` (2026-11-14).
