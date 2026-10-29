(** The equivalence structure of a Glue type is on [w : T → A] over
    the restricted context [Γ, φ], but Glue's composition meets it over
    [Γ], on the sieve of maps along which [φ] holds. A natural
    generalised element [x] of [Γ] lifts to [Γ, φ] along each map [f] of
    that sieve, and families over [x] are carried to the lift: families
    of a type over [Γ] as they are, Glue families as families of [T].
    The equivalence structure is applied to them in [GlueEquivSieve].

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.11, page 449 (the equivalence [f_eq] of
    [f⟨s'/z⟩] under [α⟨s'/z⟩] applied to [b']).

    Contents:
    1. Lifting along the sieve of a cofibration
    2. Families carried to the lift

    Layer: TypeTheory.
    Dependencies: GlueUnglueNat, GlueFamPartial,
    PresheafGlueAction, PresheafGlueFibre, PresheafPartialMap,
    PresheafCofType, KanPiApp, KanStructure, KanFamily, CubeCofibration,
    CubeSieve, CartesianCube, PresheafPiData, PresheafCwF, PresheafTypes,
    CwF; Categories Category, Functor, NaturalTransformation, Presheaf,
    Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanPiApp
  PresheafCofType PresheafPartialMap PresheafGlueFibre PresheafGlueAction GlueUnglueNat
  GlueFamPartial.

Section GlueEquivLift.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U El cart_cube (yoneda_obj cart_cube I) -> U)
    (El_pshpic : forall (I : cart_cube) (W : PiData U El cart_cube (yoneda_obj cart_cube I)),
        El (pshpic I W) <~> PiTm U El cart_cube W)
    (sigc : forall u : U, (El u -> U) -> U)
    (El_sigc : forall (u : U) (b : El u -> U), El (sigc u b) <~> {x : El u & El (b x)})
    (idc : forall u : U, El u -> El u -> U)
    (El_idc : forall (u : U) (x y : El u), El (idc u x y) <~> x = y).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation M := (psh_cwf U El cart_cube).
  Local Notation Ty := (cwf_ty M).
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation glue_fam_val := (glue_fam_val (pshpic := pshpic) (El_pshpic := El_pshpic)
    (sigc := sigc) (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).

  #[local] Instance ishprop_El_cofc_lift (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** * 1. Lifting along the sieve of a cofibration *)

  (** [x] along a map [f] where [φ] holds, as a generalised element of [Γ, φ]. *)
  Definition cof_lift {Γ : Psh} (φ : NatTrans Γ cof_psh) {c : cart_cube}
    {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x) {m : cart_cube} (f : hom m c)
    (p : ds_holds (cof_sieve φ xn) f) : GenEl (Γ := Restr Γ φ) m
    := fun l g => (x l (cat_comp g f); (El_cofc _)^-1 (ds_closed (cof_sieve φ xn) g f p)).

  Example cof_lift_value {Γ : Psh} (φ : NatTrans Γ cof_psh) {c : cart_cube}
    {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x) {m : cart_cube} (f : hom m c)
    (p : ds_holds (cof_sieve φ xn) f) (l : cart_cube) (g : hom l m)
    : (cof_lift φ xn f p l g).1 = x l (cat_comp g f)
    := idpath.

  Lemma isnaturalel_cof_lift {Γ : Psh} (φ : NatTrans Γ cof_psh) {c : cart_cube}
    {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x) {m : cart_cube} (f : hom m c)
    (p : ds_holds (cof_sieve φ xn) f)
    : IsNaturalEl (cof_lift φ xn f p).
  Proof.
    intros l k g0 g1.
    exact (path_sigma' _ (xn l k g0 _ @ ap (x k) (assoc _ _ _)) (path_ishprop _ _)).
  Qed.

  (** The lift at the identity is the point [x f]. *)
  Definition lift_id_path {Γ : Psh} (φ : NatTrans Γ cof_psh) {c : cart_cube}
    {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x) {m : cart_cube} (f : hom m c)
    (p : ds_holds (cof_sieve φ xn) f)
    : cof_lift φ xn f p m (cat_id m) = (x m f; (El_cofc _)^-1 p)
    := path_sigma' _ (ap (x m) (id_left f)) (path_ishprop _ _).

  Example lift_id_path_base {Γ : Psh} (φ : NatTrans Γ cof_psh) {c : cart_cube}
    {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x) {m : cart_cube} (f : hom m c)
    (p : ds_holds (cof_sieve φ xn) f)
    : (lift_id_path φ xn f p)..1 = ap (x m) (id_left f)
    := pr1_path_sigma _ _.

  (** * 2. Families carried to the lift *)

  (** A family of a type over [Γ], over the lift. *)
  Definition pfam_lift {Γ : Psh} (φ : NatTrans Γ cof_psh) {Z : Ty Γ} {c : cart_cube}
    {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x) {S : DSieve c} (t : PFam Z x S)
    {m : cart_cube} (f : hom m c) (p : ds_holds (cof_sieve φ xn) f)
    : PFam (psh_ty_mor U El cart_cube (incl Γ φ) Z) (cof_lift φ xn f p) (ds_pull S f).
  Proof.
    exists (fun l g h => t.1 l (cat_comp g f) h).
    intros l k g0 g1 g1' h h' e q.
    exact (t.2 l k g0 _ _ h h' _ (assoc g0 g1 f @ ap (fun z => cat_comp z f) q)).
  Defined. (* data: the carried values are computed with *)

  Example pfam_lift_value {Γ : Psh} (φ : NatTrans Γ cof_psh) {Z : Ty Γ} {c : cart_cube}
    {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x) {S : DSieve c} (t : PFam Z x S)
    {m : cart_cube} (f : hom m c) (p : ds_holds (cof_sieve φ xn) f) (l : cart_cube)
    (g : hom l m) (h : ds_holds (ds_pull S f) g)
    : (pfam_lift φ xn t f p).1 l g h = t.1 l (cat_comp g f) h
    := idpath.

  (** The action of a type over [Γ] along an arrow of [Γ, φ] is its
      action along the arrow's image. *)
  Lemma elv_cpsh_mor_incl {Γ : Psh} {φ : NatTrans Γ cof_psh} (Z : Ty Γ) {m k : cart_cube}
    {γ : Restr Γ φ m} {δ : Restr Γ φ k}
    (f : hom ((m; γ) : elements (Restr Γ φ)) (k; δ)) {γ' : Γ m} {δ' : Γ k}
    (P : γ.1 = γ') (Q : δ.1 = δ') (f' : hom ((m; γ') : elements Γ) (k; δ')) (ef : f.1 = f'.1)
    {y : El (cpsh_ob Z (m; γ.1))} {y' : El (cpsh_ob Z (m; γ'))} (ey : elv y = elv y')
    : elv (cpsh_mor (psh_ty_mor U El cart_cube (incl Γ φ) Z) f y) = elv (cpsh_mor Z f' y').
  Proof. refine (elv_cpsh_mor Z P Q _ f' _ ey). exact ef. Qed.

  (** A Glue family, over the lift, read in [T]. *)
  Definition pfam_glue_lift {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
    {A : Ty Γ} (w : PshPartialMap φ T A) {c : cart_cube} {x : GenEl (Γ := Γ) c}
    (xn : IsNaturalEl x) {S : DSieve c} (t : PFam (glue_ty w) x S)
    {m : cart_cube} (f : hom m c) (p : ds_holds (cof_sieve φ xn) f)
    : PFam T (cof_lift φ xn f p) (ds_pull S f).
  Proof.
    exists (fun l g h => glue_fam_val w xn t (cat_comp g f) h (ds_closed (cof_sieve φ xn) g f p)).
    intros l k g0 g1 g1' h h' e q. apply elv_inj.
    refine (elv_cpsh_mor T idpath idpath (g0; e)
              (restr_lift U El cofc El_cofc φ
                 ((g0; pr1_path e)
                  : hom (A := elements Γ) (l; x l (cat_comp g1 f)) (k; x k (cat_comp g1' f)))
                 (cof_lift φ xn f p l g1).2
                 (cof_lift φ xn f p k g1').2) idpath idpath @ _).
    refine ((glue_mor_at_true w
               ((g0; pr1_path e)
                : hom (A := elements Γ) (l; x l (cat_comp g1 f)) (k; x k (cat_comp g1' f)))
               _ idpath _ idpath (ds_closed (cof_sieve φ xn) g1 f p)
               (ds_closed (cof_sieve φ xn) g1' f p) (t.1 l (cat_comp g1 f) h))^ @ _).
    refine (ap elv (t.2 l k g0 _ _ h h' (pr1_path e)
                      (assoc g0 g1 f @ ap (fun z => cat_comp z f) q)) @ _).
    exact (elv_transport_El _ _)^.
  Defined. (* data: the values in [T] are computed with *)

  Example pfam_glue_lift_value {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
    {A : Ty Γ} (w : PshPartialMap φ T A) {c : cart_cube} {x : GenEl (Γ := Γ) c}
    (xn : IsNaturalEl x) {S : DSieve c} (t : PFam (glue_ty w) x S)
    {m : cart_cube} (f : hom m c) (p : ds_holds (cof_sieve φ xn) f) (l : cart_cube)
    (g : hom l m) (h : ds_holds (ds_pull S f) g)
    : (pfam_glue_lift w xn t f p).1 l g h
      = glue_fam_val w xn t (cat_comp g f) h (ds_closed (cof_sieve φ xn) g f p)
    := idpath.

End GlueEquivLift.

Arguments cof_lift {_} U El cofc El_cofc {Γ} φ {c x} xn {m} f p.
Arguments isnaturalel_cof_lift {_} U El cofc El_cofc {Γ} φ {c x} xn {m} f p.
Arguments pfam_lift {_} U El cofc El_cofc {Γ} φ {Z c x} xn {S} t {m} f p.
Arguments elv_cpsh_mor_incl {_} U El cofc El_cofc {Γ φ} Z {m k γ δ} f {γ' δ'} P Q f' ef
  {y y'} ey.
Arguments pfam_glue_lift {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w {c x} xn {S} t {m} f p.
Arguments lift_id_path {_} U El cofc El_cofc {Γ} φ {c x} xn {m} f p.
