# Pitfalls: Other tactics: cubes, presheaves and Kan fibrations

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

## Presheaves on `cart_cube`

- `assoc g f _` in a `Build_NatTrans` between presheaves on `cart_cube`,
  "is expected to have type hom k ?c": `g : hom m k` lives in `opposite
  cart_cube`; `change (hom (A := cart_cube) k m) in g` (2026-10-29).
- `Build_Functor` on `opposite cart_cube` with `fun c => Build_HSet
  (DSieve c)` leaves `IsHSet` as a goal: pass it (2026-10-29).
- `psh_pi_ty ... A B` never finishing to elaborate, in a section where
  `pshpic : forall I : cart_cube, ...` is written out with its own
  universes: declare `Γ`, `A`, `B` first and read the hypotheses' types
  off the Π-type by `ltac`, as `KanPiApp`'s `pi_at` does (2026-10-29).
- "Cannot infer this placeholder" at a pair in the elements of a
  presheaf, `(u; idpath)` ascribed `: hom ((I; γ) : elements Γ) (J; fmor
  Γ u γ)`, or `(L; cat_id L)` of a representable: use `elem_mor K u γ`.
  For `(u; e)` out of a comprehension, `cbn in u, e. destruct e`
  (2026-10-29).
- "cannot satisfy constraint `cat_hom K c c0 == cat_hom K c0 c`" in the
  elements of `yoneda_obj K c`: take `c d : opposite K`, `u : hom c d`,
  and `@id_left K _ _ _ _ d c u` for the laws (2026-10-29).
- "Illegal application (Non-functional construction)" from `ap (fun T :
  NatTrans _ _ => T m g) p`, or `ap (fun s => nt_component s m) P`
  failing, when reading a path of natural transformations at a point:
  the component is a `hom` of `hset_precategory`. Name the
  presheaves, `ap (fun T : NatTrans X Y => T m w) p`, or use `ap10 (apD10
  (ap (@nt_component _ _ _ _) P) m) z`; `components_of` is not a name here
  (2026-10-29).

## Codes and `El`

- "a is already used" after `snapply (Build_CodePsh ... (fun a b f w =>
  ...))`: `snapply` keeps the binder names; `refine (Build_CodePsh ... _
  _)` (2026-10-29).
- `apply ap` failing after `path_codepsh` with `idpath`, unable to see
  through `transport ... 1`: `refine (ap (El_sigc _ _)^-1 _)`
  (2026-10-29).
- `unfold` or `rewrite !eisretr` hanging or running out of memory on a code `(El_pshpic
  _ _)^-1` of an inline Π-term: define the Π-term alone (`glue_fam_tm`),
  use `eisretr _ (glue_fam_tm f)` through `ap`, and never unfold the code
  (2026-10-29).
- `transport (fun t => El (@?F t)) ?p ?w` not matching over `El : U ->
  HSet`, `El u` being a coercion: transport along `El` itself, `transport
  El (ap F p) w`, closing with `transport_pp El`. A lemma on `transport _
  e` with `e` left to unification, or written `(cat_id a).2`, may set both
  ends to one type: take `e` from the goal, or `rewrite`, and give a code
  path by `unshelve refine (lemma _ _ _ _ @ _); [exact idpath | ...]`
  (2026-10-29).

## Implicit arguments of `elv`, `pfam` and agreements

Lemmas over `elv`, `PFam`, `Tube`, `Cap` and `PAgree` often fail to
unify, or elaborate at the wrong universe, until their implicit
arguments are given (2026-10-30):

- `ap elv q`, or of a value transported along a path of types,
  elaborating at `default_TruncType` and failing to compose: `ap (elv (U
  := U) (El := El) (u := cpsh_ob T _)) q`, or `(El := El)`.
- `KanPiApp.elv_transport (fun B => cpsh_ob B (m; x m f)) e y`, "`(m; x m
  f)` has type `{x : _ & ?P x}` ... `cat_ob ?D`": annotate `fun B : Ty Δ
  => ...`. For `elv_transport`, pass the family.
- `elv_cpsh_mor C P Q f f' idpath ey`, failing for `f` a `restr_lift` and
  `f'` a pair: pass `_` for the arrow equation and close with `1:
  reflexivity`. Generic lemmas over `Θ : Psh` may need `@elv_pfam _ U El
  Ext B ...` or `@elv_cpsh_mor _ U El Ext B (cube k) (cube j) ...`.
- `kan_comp_elv` or `elv_pfam` on an `elv` typed in `A` with values in
  `psh_ty_mor (incl Γ φ) A`, failing to unify `cpsh_ob A (m; _)`: name
  the lines and family, `kan_comp_elv (C := psh_ty_mor ...) (x := ...)
  (x' := ...)`, and ascribe a `Cap` or `Tube` as a `PFam`. `elv_pfam _ q _
  _` under `pfam_push` needs the family.
- `refine (elv_pfam_line _ _ m f h @ _)` against `pfam_push σ E xn
  (...)`: bind the path and family with `match goal with |- elv
  ((transport _ ?P ?w).1 m f h) = _ => ... end` and pass both. An
  agreement needs a cast `(a : PAgree (A := E) (pfam_push ...)
  (pfam_push ...))`.
- A `Tube A x φ` or `Cap A x r` given to `pfam_join`, `pagree_join`,
  `pagree_join_l` or `_r`, failing since `S` is pulled back along
  `cube_wk`: give `(A := E) (S := ds_pull ...) (S' := ds_pull ...)`,
  unfolding `path_tube`; or destruct `ds_holds_or (ds_pull β wk) (ds_pull
  S wk) f` first.
- `cap_read`, whose `PFam` has two universes identified, not fitting
  `kan_comp`'s `Cap` over section variables: pass it through `pfam_mono
  (fun _ _ p => p)`.
- `id_ext_line` or `coe_ext_same` with pointwise paths inline, failing on
  `?ρ`: use named holes `?[pb]` filled by `exact` of a term `pose`d
  before. `path_fill_line` after `path_fill_subst`: give the families,
  with `isnaturalel_restrict (cube_wk n) (isnaturalel_push σ xn)`.

## Inline terms: state them as lemmas

- "Unable to unify", or `exact` slow or out of memory, at an argument
  proved inline: state it as a lemma and pass its name (2026-10-29). Met as:
  `path_codepsh_pointwise` with `p @ q` inline, "Unable to unify
  `cat_idm ...` with `e.2`"; `pagree_mono` with an inclusion proved
  inside another definition; a path of codes left as an evar (25 s); a
  `pose` of `path_forall` with `t`'s type left open, which ran out of
  memory (state it with `assert`). `match goal` on `cpsh_mor_elem` picks
  the outer `cpsh_mor`: pass the morphisms.
- `exact` timing out at 30 s on a lemma about `PresheafGlueFibre.unglue`
  stated with `(unglue_map w).1`: restate it with `(ungl w).1`, proved by
  `exact` of the first. One `exact (p^ @ ap F (t.2 _ _ _ _ _ h _ e q) @
  (lemma ...)^)` through a restricted tube: split with `refine (_ @ _)`
  and give the restricted problem, `genel_restrict (cube_lift h) x`,
  `tube_restrict h t` (2026-10-29).
- `genel_restrict h x` equal to a line only pointwise, with congruence
  lemmas seeming needed to rewrite under it: none is; state the lemma at
  any `x'` with a pointwise path, then `path_forall` twice and `destruct`
  (2026-10-29).
