# Pitfalls: Other tactics: cubes, presheaves and Kan fibrations

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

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
