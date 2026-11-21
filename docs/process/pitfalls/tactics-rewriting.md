# Pitfalls: Other tactics: cbn, rewrite, change and apply

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

## rewrite

- `rewrite lemma` or `rewrite !lemma` with its arguments left open, which
  takes the wrong match, so that it or a later rewrite fails with "Found
  no subterm matching", or tries every match and hangs or runs out of
  memory. Wrong match: the first `exp (- ?x)`, the first power in
  `rewrite INR_nat_pow`, `length (?P ++ ?Q)` inside a `set` definition's
  body, a summand that unfolds to a sum for `sum_fin_plus`, and every `1`
  for `rewrite <- exp_0`, inside the numeral `2` as well. A repeated
  rewrite also goes on into a definition that reduces to a product:
  `rewrite !Rabs_mult` unfolds `gauss_kernel e x`, and `rewrite
  !Cmod_mult` takes `npow w (S n)` one step too far. Hang:
  `rewrite !(Rmax_comm _ 1)` unfolds `dec_max` at each match; a pattern
  such as `kronecker (R := P) _ _ _` in a determinant of polynomials
  unfolds the Leibniz sum. Give the arguments, `exp_Ropp (ln t)`,
  `(INR_nat_pow 2)`, `(sum_fin_plus _ (fun i => D * E i))`, `(Rabs_mult
  (w s))`; count the rewrites, `rewrite Cmod_mult, Cmod_mult`; rewrite
  under an explicit `ap`; or assert the fact and `rewrite ... in` it. A
  `Scalar` there may pick the polynomials' action: write `scalar
  (kronecker (R := R) n i l)`. A repeated rewrite whose lemma's left
  side contains its right side, as `rewrite <- !(lemma u m)` with
  `update (fin_snoc_dep u m) (inr tt) a = fin_snoc_dep u a`, makes a new
  match each time and hangs: write the path out, `(ap Φ (lemma u m a))^
  @ ...` (2026-11-20).
- `rewrite <- !assoc` in a category, then a later `rewrite` or `set` of a
  constant, "Found no subterm matching": the rewrite also went inside a
  constant whose body is a `cat_comp` (`glue_plus`, `cwf_glue_pair ·
  ρ⁻¹`) and unfolded it. Reassociate with `refine (assoc' _ _ _ @ ap
  (cat_comp _) ... @ _)` chains instead. `rewrite (ty_subst_hom_comp M)`
  and `tm_along_comp` split an `iso_comp` such as `pm_pi_cmp_iso` the
  same way, even after `set`: give the first morphism, `rewrite
  (ty_subst_hom_comp M s f)`, or the second, `(ty_subst_hom_comp M s _
  (tymor _ _))` (2026-11-15).
- `rewrite`, "Found no subterm matching", on a goal that is a β-redex
  `(fun x => P x) (class_of _ f)`, as after `refine (ff_hom_ind …)` or
  `srapply Quotient_ind_hprop; intro f`: `rewrite` does not see through
  it; `cbv beta` first (2026-11-16).
- `rewrite <- (lp_norm_square circle_measure)`, "Found no subterm
  matching `l2_inner circle_measure ?M ?M`", on a goal that `change`
  put in that form: the goal's implicit instance terms differ from the
  lemma's though they are convertible. Apply the lemma by conversion,
  `refine (transport (fun y => y < eps) (lp_norm_square circle_measure
  _) _)` (2026-11-21).
- `rewrite (e : (2 : R) = 1 + 1)`, "subgoal identical to the original
  goal": `2` already is `1 + 1` (2026-11-01).
- `rewrite` leaving goals after the main one: `rewrite update_update in h1`
  a `Funext`; `rewrite (integral_scal mu c)` or `rewrite (integral_plus
  mu)` the `IsMeasurableMap` and `IsIntegrable` arguments, though the
  hypotheses are in context; a lemma whose `lem` or `ua` moved after its
  explicit arguments, the moved binder. Name the arguments, by position
  (`@lemma _ t r _ φ ua`) where `(ua := ua)` is refused, or close the
  goals by number, `2: exact m.`, before the next tactic (2026-11-19).
- `rewrite <- e` changing more of the goal than before, once a section
  constant became a lemma's argument: it now also matches the copies the
  constant had hidden, and a later `exact` that undid the rewrite fails
  with "has type … while it is expected to have type". Drop the step
  that undid it, or rewrite under an explicit `ap` (2026-11-19).
- `rewrite` of a term it fails to elaborate though the same term checks
  elsewhere: `rewrite (_ : P) by tac`, "Cannot infer this placeholder";
  `rewrite (lemma ... (fun _ _ _ b => b)) in h`, "`⊥ a` expected `⊥ a0`",
  a term `pose proof` accepts. State the equation first, `assert (E : P)
  by tac` or `pose proof`, then `rewrite E` (2026-11-13).
- In an `Ltac` definition, a hypothesis named in a tactic's term,
  `rewrite ?(lemma f)` or `revert c h` ("Hypothesis c was not found in
  the current environment"), is resolved where the tactic is defined,
  not where it runs. Write `rewrite ?lemma` and let unification find the
  argument, or take the names as arguments, `Local Ltac reduce c h :=
  revert c h; …` (2026-11-16).

## cbn and change

- `cbn` unfolding more, or less, than the goal needs; then `rewrite`,
  "Found no subterm matching", `ring_paths`, "not a valid ring equation",
  or a lemma fails on what it left. Too much: `n + m` to `nat_iter n S m`;
  `INR (S k)` to `1 + INR k` on one side only; `cat_comp` to
  `catcomp_hset ...` on `cart_cube`; a `DecidablePaths (Fin k.+1)` in
  `update` to a `fix`; `nat_split`, `nat_double` of a symbolic code to
  nested matches; a composite of equivalences into a classifying space
  (past 4 GB). Leave `cbn` out and `change` to the written form, restrict
  it (`cbn [fst snd]`, `cbn [tdec]`, `cbn beta`), or state the unfolding
  once as an `Example ... := idpath` lemma and rewrite. Too little: `cbn`
  does not unfold `C_norm_sq (Build_C x y)`, and `sum_range f (S n)` stays
  folded under `cbn [sum_range]`; `unfold C_norm_sq. cbn.` gives `x * x +
  y * y`, and `unfold sum_range. cbn.` expands the sum (2026-11-06).
- `change` to an unfolded form timing out, as from `iso_inv (iso_is_iso
  (glue_subst_iso m z))` to its composite: `unfold` the constants and
  name the projections, `unfold cwf_glue_subst, glue_subst_iso; cbn
  [iso_inv iso_is_iso iso_comp functor_on_iso fmor ty_subst_functor]`,
  which is instant (2026-11-15).
- `change (U x) in h`, `Not a type`, with `U : X -> HProp`: use `transport
  (fun u => U u) e h` or `Trunc_rec` (2026-11-05).
- `change (sum_range f (S (S m))) with (...)` on `sum_range f (S m + 1)`
  running and changing nothing, as `S m + 1` is not convertible to `S (S
  m)`: `nat_add` recurses on its first argument. Rewrite `nat_add_comm (S m)
  1`, unfold with `assert (sp : ... = ...) by reflexivity`, and `rewrite
  sp`. A depth `S e + d` needs `change` to `S (e + d)` (2026-11-01).

## apply, exact and refine

- `apply` unfolding a definition while it unifies, or never ending. An
  order lemma against `≤` on `R` or `derivable_pt_lim`: a page-long
  universe dump or failure to unify two `Trunc (-1)` bodies, as `apply`
  unfolds `≤` to its or-definition; use `refine`: `refine
  (expectation_mono P _ _ _)`, `refine (derivable_pt_lim_scal _ _ 0 _ _)`,
  `refine (derivable_pt_lim_sum_fin n (fun j t => _) _ 0 _)`. `repeat
  apply Rmult_le_pos` on `0 ≤ x * g`, `g` a `set` variable, unfolds and
  splits `g`: give the product's proof term. `apply (Rmult_le_compat_l _ _
  _ h)` on `d * u ≤ d * v`, printed exactly as the lemma's conclusion,
  never ended (a build killed by its timeout, with no error) once a
  section's constant had become a section variable, and `exact` of a
  proof with the same printed type hung too, while `change` to it was
  instant: give the factor, `refine (Rmult_le_compat_l (d k x) _ _ h _)`.
  Find such a step with truncated copies, then `try (timeout 5 tac; idtac
  "ok")` lines after a `Show.` (2026-11-14).
- `apply path_cmap` on `CMap (sub_dist Rdist (closed_interval a b)) nV`,
  then "2 goals are focused": `apply` leaves the instance `IsMetric dI` as
  a goal. Write `apply path_cmap; [exact _ | ]` (2026-11-07).
- `exact` or `refine` failing to unify a projection or a large path,
  "has type … while it is expected to have type": `exact
  (path_sigma_hprop _ _ h)` for `F p = p` on a ball, "`K x = x` … `?u.1
  = ?v.1`", as the unifier does not reduce `(F p).1`: `apply
  path_sigma_hprop. exact h.`; `refine (lemma _ _ a idpath)` for a
  transport lemma whose path comes from `path_codepsh` or
  `path_nattrans`: take the path from the goal, `match goal with |-
  (transport _ ?p ?N).1 a = _ => exact (lemma p N a idpath) end`
  (2026-11-07).
- `transport` with motive `(fun w => _ ≤ w)`, a stack overflow from
  unfolding `ip_norm`: give the left side, or the path's type (2026-10-22).
- `snrapply` warns as deprecated: write `snapply` (2026-10-29).

## Order names, computation and arithmetic

- `transitivity`, `irreflexivity` or `reflexivity _` on an order failing.
  `Overture.transitivity`, "Could not find an instance for
  Overture.Transitive le": import `Hierarchy/Orders`. `irreflexivity lt
  b' r'`, "of type Empty cannot be applied": a kernel module loading
  Coq-HoTT's `Classes` changes `Arguments` in every importer; write
  `irreflexivity (R := lt) x`. `reflexivity _` for `a ≤ a` in `[0, ∞]`,
  "Unable to satisfy ... relation_equivalence": close it with
  `ennreal_solve` (2026-11-14).
- `Example ... := idpath` failing or exponential. A component of a lemma's
  result needs the lemma closed with `Defined`. A `Fixpoint` naming its
  recursive call more than once unfolds each copy: pass the call once to a
  helper. A `pb_lift` over `hset_pullbacks` or `bp_pair (binproducts_hset A
  B) f g x` is opaque: state it after a projection, through `pb_lift_pr1`
  and `ap10`, or prove the pointwise path with `path_prod`. `subst` of a
  term of `Logic/Syntax` over a constant rebuilds its `Fin 0` function:
  keep constants out (2026-10-31).
- `nat_norm` failing on a goal with a `set` variable: it reads the
  variable as an atom, so `unfold` it first (2026-10-31).
- `nat_cring` failing on an identity of naturals written with the
  hierarchy's `+` on `nat`: it reads `+`, `*`, `S` and numerals only as
  `nat_add`, `nat_mul` (`%nat`) (2026-10-22).
- "Cannot change h, it is used in hypothesis hv" inside a section: a
  `Let hv := … h …` puts `hv` in every proof's context, so `rewrite p
  in h` fails. Rewrite a copy, `pose proof h as q; rewrite p in q`
  (2026-11-21).
- A goal `(if dec (1%nat = d.+2) then a else b) = b`, at a variable `d`
  too: `reflexivity` closes it, since `dec` on `nat` computes on the
  successors it is given; no case split is needed (2026-11-21).
