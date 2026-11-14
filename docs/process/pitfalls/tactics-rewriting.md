# Pitfalls: Other tactics: cbn, rewrite, change and apply

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `apply path_cmap` on `CMap (sub_dist Rdist (closed_interval a b)) nV`, then "2 goals are focused": `apply` leaves the instance `IsMetric dI` as a goal. Write `apply path_cmap; [exact _ | ]` (2026-11-07).
- `exact (path_sigma_hprop _ _ h)` for `F p = p` on a ball `cball nC c r`, "`h` has type `K x = x` while it is expected to have type `?u.1 = ?v.1`": the unifier does not reduce `(F p).1`. `apply path_sigma_hprop. exact h.` works (2026-11-07).
- `rewrite lemma` or `rewrite !lemma` with its arguments left open, taking
  the wrong match, so that it or a later rewrite fails with "Found no
  subterm matching": the first `exp (- ?x)`, the first power in `rewrite
  INR_nat_pow`, `length (?P ++ ?Q)` inside a `set` definition's body, a
  summand that unfolds to a sum for `sum_fin_plus`. A repeated rewrite
  also goes on into a definition that reduces to a product:
  `rewrite !Rabs_mult` unfolds `gauss_kernel e x`, and `rewrite !Cmod_mult`
  takes `npow w (S n)` one step too far. Give the arguments,
  `exp_Ropp (ln t)`, `(INR_nat_pow 2)`, `(sum_fin_plus _ (fun i => D * E
  i))`, `(Rabs_mult (w s))`, or count the rewrites, `rewrite Cmod_mult,
  Cmod_mult` (2026-11-06).
- `rewrite` hanging or out of memory: `rewrite !(Rmax_comm _ 1)` tries each
  match, unfolding `dec_max`; a pattern such as `kronecker (R := P) _ _ _`
  in a determinant of polynomials unfolds the Leibniz sum. Name the
  arguments, or rewrite under an explicit `ap`. A `Scalar` there may pick
  the polynomials' action: write `scalar (kronecker (R := R) n i l)`
  (2026-10-22).
- `rewrite` leaving goals after the main one: `rewrite update_update in h1`
  a `Funext`, and `rewrite (integral_scal mu c)` or `rewrite (integral_plus
  mu)` the `IsMeasurableMap` and `IsIntegrable` arguments, though the
  hypotheses are in context. Name the arguments, or close the goals by
  number, `2: exact m.`, before the next tactic (2026-11-06).
- `rewrite (_ : P) by tac`, "Cannot infer this placeholder": `assert (E : P)
  by tac; rewrite E; clear E`. `nat_norm` reads a `set` variable as an atom,
  so `unfold` it first (2026-10-31).
- `rewrite <- exp_0` rewrites every `1`, inside the numeral `2` as well. And
  `rewrite (e : (2 : R) = 1 + 1)`, "subgoal identical to the original goal":
  `2` already is `1 + 1`. Assert the fact and `rewrite ... in` it
  (2026-11-01).
- `cbn` unfolding more than the goal needs; then `rewrite`, "Found no
  subterm matching", `ring_paths`, "not a valid ring equation", or a lemma
  fails on what it left. Cases: `n + m` to `nat_iter n S m`; `INR (S k)`
  to `1 + INR k` on one side only; `cat_comp` to `catcomp_hset ...` on
  `cart_cube`; a `DecidablePaths (Fin k.+1)` in `update` to a `fix`;
  `nat_split`, `nat_double` of a symbolic code to nested matches; a
  composite of equivalences into a classifying space (past 4 GB). Leave
  `cbn` out and `change` to the written form, restrict it (`cbn [fst
  snd]`, `cbn [tdec]`, `cbn beta`), or state the unfolding once as an
  `Example ... := idpath` lemma and rewrite (2026-11-06).
- `cbn` leaving a definition folded, then `rewrite`, "Found no subterm
  matching": `cbn` does not unfold `C_norm_sq (Build_C x y)`, and
  `sum_range f (S n)` stays folded under `cbn [sum_range]`. `unfold
  C_norm_sq. cbn.` gives `x * x + y * y`; `unfold sum_range. cbn.`
  expands the sum (2026-11-06).
- `apply`, an order lemma against `≤` on `R` or `derivable_pt_lim`: a
  page-long universe dump or failure to unify two `Trunc (-1)` bodies, as
  `apply` unfolds `≤` to its or-definition. Use `refine`: `refine
  (expectation_mono P _ _ _)`, `refine (derivable_pt_lim_scal _ _ 0 _ _)`,
  `refine (derivable_pt_lim_sum_fin n (fun j t => _) _ 0 _)` (2026-11-05).
- `repeat apply Rmult_le_pos` on `0 ≤ x * g`, `g` a `set` variable: it
  unfolds and splits `g`. Give the product's proof term (2026-10-24).
- `change (U x) in h`, `Not a type`, with `U : X -> HProp`: use `transport
  (fun u => U u) e h` or `Trunc_rec` (2026-11-05).
- `change (sum_range f (S (S m))) with (...)` on `sum_range f (S m + 1)`
  running and changing nothing, as `S m + 1` is not convertible to `S (S
  m)`: `nat_add` recurses on its first argument. Rewrite `nat_add_comm (S m)
  1`, unfold with `assert (sp : ... = ...) by reflexivity`, and `rewrite
  sp`. A depth `S e + d` needs `change` to `S (e + d)` (2026-11-01).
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
  `pseudo_order_antisym _ _ (r, r)`. `Overture.transitivity` then failing,
  "Could not find an instance for Overture.Transitive le", needs
  `Hierarchy/Orders` imported (2026-11-02).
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
- `nat_cring` failing on an identity of naturals written with the
  hierarchy's `+` on `nat`: it reads `+`, `*`, `S` and numerals only as
  `nat_add`, `nat_mul` (`%nat`) (2026-10-22).
- `rewrite (lemma ... (fun _ _ _ b => b)) in h` failed to elaborate a proof of
  `reads_below 0 ⊥` ("`⊥ a` expected `⊥ a0`") that `pose proof` of the same term accepts.
  `pose proof` the equation, then `rewrite` it (2026-11-13).
