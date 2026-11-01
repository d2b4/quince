(** The type of the universe's composite. For a tube [t] on [φ] and
    a cap [b] at [r] in the universe, over a natural line [x] at
    [[n + 1]], the composite at the end [r'] is a Glue type over
    [y[n]] whose cofibration is [φ ∨ (r = r')]. Its type there is [t]
    and [b] read at [r'] and joined, decoded to a Kan type; its base is
    the cap read at [r]. The comparisons are of classifying maps into
    the universe: on [φ] the joined type is [E(r')], the type of the
    tube at [r'] ([UnivPartial.tube_end_ty]); on [r = r'] it is the cap
    at [r]; and on [φ], [E(r)] is the cap at [r]. The types are equal
    by decoding equal maps, so no fibre is compared by hand.

    Original over UnivPartial and KanJoin, following Angiuli, Brunerie,
    Coquand, Harper, Hou and Licata, "Syntax and models of Cartesian
    cubical type theory", MSCS 31(4) (2021), section 2.12, page 450:
    [com^{z:r→r'}_U (α ↦ z.T)(B) ≡ Glue [α ↦ (T⟨r'/z⟩, (λx.coe^{z:r'→r}
    T(x), e)), r = r' ↦ (B, (λx.x, e'))] (B)], read here for the types
    of the two faces and the base.

    Contents:
    1. Restricted contexts of cubes
    2. The tube and the cap at the end [r'], joined
    3. The decoded types
    4. The classifying maps compared

    Layer: TypeTheory.
    Dependencies: UnivPartial, KanJoin, FibDecode, FibUniverse, LineEnds,
    KanStructure, KanFamily, PresheafCofType, PresheafTypes,
    CubeCofibration, CubeSieve, CartesianCube; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements, Yoneda;
    Hierarchy Lattice; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Lattice.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCwF PresheafCofType KanFamily KanStructure KanSubst KanJoin LineEnds FibUniverse
  FibDecode UnivPartial.

Section UnivCompType.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true)).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).
  Local Notation F := (fib_presheaf U0 El0).
  Local Notation Restr := (psh_restrict U0 El0 cofc El_cofc).
  Local Notation cof_point := (cof_point U0 El0 cofc El_cofc).
  Local Notation cof_holds := (cof_holds U0 El0 cofc El_cofc).

  #[local] Instance ishprop_El0_cofc (b : Bool) : IsHProp (El0 (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** * 1. Restricted contexts of cubes *)

  (** [y c, S → y c, S'] for [S ⊆ S']. *)
  Definition restr_mono {c : cart_cube} {S S' : DSieve c}
    (i : forall (m : cart_cube) (f : hom m c), ds_holds S f -> ds_holds S' f)
    : NatTrans (Restr (y c) (ds_cof S)) (Restr (y c) (ds_cof S')).
  Proof.
    snapply (Build_NatTrans _ _ (Restr (y c) (ds_cof S)) (Restr (y c) (ds_cof S'))
               (fun m z => cof_point S' z.1 (i m z.1 (cof_holds S z)))).
    intros m k g. apply path_forall; intro z. apply path_sigma_hprop. reflexivity.
  Defined. (* data: the comparisons below are along it *)

  Example restr_mono_map {c : cart_cube} {S S' : DSieve c}
    (i : forall (m : cart_cube) (f : hom m c), ds_holds S f -> ds_holds S' f) (m : cart_cube)
    (z : Restr (y c) (ds_cof S) m) : (restr_mono i m z).1 = z.1 := idpath.

  Lemma psh_ty_mor_comp {Θ Γ Δ : Psh} (s : NatTrans Θ Γ) (s' : NatTrans Γ Δ)
    (E : CodePsh U0 El0 (elements Δ))
    : psh_ty_mor U0 El0 cart_cube s (psh_ty_mor U0 El0 cart_cube s' E)
      = psh_ty_mor U0 El0 cart_cube (nattrans_comp s s') E.
  Proof.
    snapply path_codepsh; [reflexivity|]. intros a b f z. cbn.
    apply (ap (fun h => cpsh_mor E h z)). apply path_sigma_hprop. reflexivity.
  Qed.

  (** [(f ⟨r'⟩) wk = f]. *)
  Lemma end_wk_path {n : nat} (r' : dim_term n) {m : cart_cube} (f : hom m (cube n))
    : cat_comp (cat_comp f (dim_inst n r')) (cube_wk n) = f.
  Proof. exact ((assoc _ _ _)^ @ ap (cat_comp f) (dim_inst_wk n r') @ id_right f). Qed.

  (** Where [r f = r' f], [f ⟨r'⟩] lies on the face [z = r]. *)
  Lemma end_cap_holds {n : nat} (r r' : dim_term n) {m : cart_cube} (f : hom m (cube n))
    (p : ds_holds (ds_eq r r') f) : ds_holds (cap_sieve n r) (cat_comp f (dim_inst n r')).
  Proof.
    apply (snd (ds_holds_eq _ _ _)). apply (fst (ds_holds_eq _ _ _)) in p.
    exact (p^ @ (ap (dim_subst r) (end_wk_path r' f))^ @ dim_subst_comp r _ _).
  Qed.

  Lemma end_holds {n : nat} (r : dim_term n) {m : cart_cube} (f : hom m (cube n))
    : ds_holds (cap_sieve n r) (cat_comp f (dim_inst n r)).
  Proof. exact (end_cap_holds r r f (snd (ds_holds_eq r r f) idpath)). Qed.

  (** [(r f)/z ∘ (f ⊕ 1) = f ⟨r⟩], the end of the line of [f]. *)
  Lemma inst_lift {k n : nat} (r : dim_term n) (f : hom (cube k) (cube n))
    : cat_comp (dim_inst k (dim_subst r f)) (cube_lift f) = cat_comp f (dim_inst n r).
  Proof.
    apply path_forall. intros [i|[]]; cbn; [|reflexivity]. destruct (f i); reflexivity.
  Qed.

  (** Where [r f = r' f], [f ⟨r⟩ = f ⟨r'⟩]. *)
  Lemma inst_eq {n : nat} (r r' : dim_term n) {m : cart_cube} (f : hom m (cube n))
    (p : ds_holds (ds_eq r r') f) : cat_comp f (dim_inst n r) = cat_comp f (dim_inst n r').
  Proof.
    apply (fst (ds_holds_eq _ _ _)) in p. apply path_forall. intros [i|[]]; [reflexivity|].
    exact p.
  Qed.

  Context (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c).

  Local Notation UTy Γ := (fib_univ_ty U0 El0 U El uf e_uf Γ).
  Local Notation upart := (upart U0 El0 cofc El_cofc U El uf e_uf).

  (** A partial element of the universe at equal maps. *)
  Lemma pfam_ap {Γ : Psh} {c : cart_cube} {x : GenEl (Γ := Γ) c} {S : DSieve c}
    (t : PFam (UTy Γ) x S) {m : cart_cube} {f f' : hom m c} (q : f = f')
    (h : ds_holds S f) (h' : ds_holds S f') : t.1 m f h = t.1 m f' h'.
  Proof. destruct q. exact (ap (t.1 m f) (path_ishprop h h')). Qed.

  (** * 2. The tube and the cap at the end [r'], joined *)

  Context {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (UTy Γ) x φ) (b : Cap (UTy Γ) x r)
    (a : PAgree (A := UTy Γ) t b).

  Local Notation xe := (genel_restrict (Γ := Γ) (dim_inst n r') x).
  Local Notation ψ := (ds_eq r r').

  Definition end_tube : PFam (UTy Γ) xe φ.
  Proof.
    refine (pfam_mono (A := UTy Γ) (S' := ds_pull (ds_pull φ (cube_wk n)) (dim_inst n r')) _
              (pfam_restrict (A := UTy Γ) (dim_inst n r')
                 (t : PFam (UTy Γ) x (ds_pull φ (cube_wk n))))).
    intros m f p. exact (transport (fun g => ds_holds φ g) (end_wk_path r' f)^ p).
  Defined. (* data: the join is computed with *)

  Definition end_cap : PFam (UTy Γ) xe ψ.
  Proof.
    refine (pfam_mono (A := UTy Γ) (S' := ds_pull (cap_sieve n r) (dim_inst n r')) _
              (pfam_restrict (A := UTy Γ) (dim_inst n r') (b : PFam (UTy Γ) x (cap_sieve n r)))).
    intros m f p. exact (end_cap_holds r r' f p).
  Defined. (* data: the join is computed with *)

  Example end_tube_value (m : cart_cube) (f : hom m (cube n)) (p : ds_holds φ f)
    : end_tube.1 m f p
      = t.1 m (cat_comp f (dim_inst n r'))
          (transport (fun g => ds_holds φ g) (end_wk_path r' f)^ p)
    := idpath.

  Example end_cap_value (m : cart_cube) (f : hom m (cube n)) (p : ds_holds ψ f)
    : end_cap.1 m f p = b.1 m (cat_comp f (dim_inst n r')) (end_cap_holds r r' f p) := idpath.

  Lemma pagree_end : PAgree (A := UTy Γ) end_tube end_cap.
  Proof. exact (pagree_mono _ _ (pagree_restrict _ a)). Qed.

  Definition ucomp_fam : PFam (UTy Γ) xe (ds_or φ ψ)
    := pfam_join end_tube end_cap pagree_end.

  Example ucomp_fam_value (m : cart_cube) (f : hom m (cube n)) (h : ds_holds (ds_or φ ψ) f)
    : ucomp_fam.1 m f h
      = match orb_case _ _ h with inl p => end_tube.1 m f p | inr p => end_cap.1 m f p end
    := idpath.

  (** * 3. The decoded types *)

  (** The composite's type, over [y[n], φ ∨ (r = r')]. *)
  Definition ucomp_tm : NatTrans (Restr (y (cube n)) (ds_cof (ds_or φ ψ))) F
    := upart (isnaturalel_restrict _ xn) ucomp_fam.

  Example ucomp_tm_value (m : cart_cube) (z : Restr (y (cube n)) (ds_cof (ds_or φ ψ)) m)
    : ucomp_tm m z = e_uf m (ucomp_fam.1 m z.1 (cof_holds _ z)) := idpath.

  Definition ucomp_ty : CodePsh U0 El0 (elements (Restr (y (cube n)) (ds_cof (ds_or φ ψ))))
    := psh_ty_mor U0 El0 cart_cube ucomp_tm (fib_el U0 El0).

  Example ucomp_ty_ob (m : cart_cube) (z : Restr (y (cube n)) (ds_cof (ds_or φ ψ)) m)
    : cpsh_ob ucomp_ty (m; z) = cpsh_ob (ucomp_tm m z).1 (m; cat_id m) := idpath.

  Definition ucomp_kan : KanStr ucomp_ty := fib_decode_kan U0 El0 ucomp_tm.

  Example ucomp_kan_value
    : ucomp_kan = upart_kan U0 El0 cofc El_cofc U El uf e_uf (isnaturalel_restrict _ xn) ucomp_fam
    := idpath.

  (** The cap at the end [r], [f ↦ b (f ⟨r⟩)], over [y[n]]. *)
  Definition cap_end_at (m : cart_cube) (f : hom m (cube n)) : fib_ob U0 El0 m
    := e_uf m (b.1 m (cat_comp f (dim_inst n r)) (end_holds r f)).

  Definition cap_end_tm : NatTrans (y (cube n)) F.
  Proof.
    snapply (Build_NatTrans _ _ (y (cube n)) F cap_end_at).
    intros m k g. apply path_forall; intro f.
    change (hom (A := cart_cube) k m) in g. change (hom (A := cart_cube) m (cube n)) in f.
    pose (q := assoc g f (dim_inst n r)).
    exact (ap (e_uf k) (b.2 m k g _ _ _ _ (xn m k g _ @ ap (x k) q) q)^ @ eisretr _ _).
  Defined. (* data: the cap type computes by it *)

  Example cap_end_tm_value (m : cart_cube) (f : hom m (cube n))
    : cap_end_tm m f = e_uf m (b.1 m (cat_comp f (dim_inst n r)) (end_holds r f)) := idpath.

  Definition cap_end_ty : CodePsh U0 El0 (elements (y (cube n)))
    := psh_ty_mor U0 El0 cart_cube cap_end_tm (fib_el U0 El0).

  Definition cap_end_kan : KanStr cap_end_ty := fib_decode_kan U0 El0 cap_end_tm.

  Example cap_end_kan_value
    : cap_end_kan = kan_subst cap_end_tm (fib_el U0 El0) (fib_el_kan U0 El0) := idpath.

  Example cap_end_ty_ob (m : cart_cube) (f : hom m (cube n))
    : cpsh_ob cap_end_ty (m; f) = cpsh_ob (cap_end_at m f).1 (m; cat_id m) := idpath.

  (** * 4. The classifying maps compared *)

  Local Notation incl S := (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof S)).
  Local Notation in_l := (fun (m : cart_cube) (f : hom m (cube n)) (p : ds_holds φ f)
                           => snd (ds_holds_or φ ψ f) (inl p)).
  Local Notation in_r := (fun (m : cart_cube) (f : hom m (cube n)) (p : ds_holds ψ f)
                           => snd (ds_holds_or φ ψ f) (inr p)).
  Local Notation line := (cube_line U0 El0 cofc El_cofc φ).
  Local Notation dt s := (de_term U0 El0 cofc El_cofc φ s).

  (** On [φ], the composite's type is [E(r')]. *)
  Lemma ucomp_tm_tube
    : nattrans_comp (restr_mono in_l) ucomp_tm = nattrans_comp (cl_end line (dt r')) (upart xn t).
  Proof.
    apply path_nattrans; intro m. apply path_forall; intro z. cbn. apply (ap (e_uf m)).
    refine ((pagree_join_l end_tube end_cap pagree_end m z.1 (cof_holds φ z) _)^ @ _).
    exact (pfam_ap t (inst_lift r' z.1)^ _ _).
  Qed.

  (** On [r = r'], it is the cap at [r]. *)
  Lemma ucomp_tm_cap
    : nattrans_comp (restr_mono in_r) ucomp_tm = nattrans_comp (incl ψ) cap_end_tm.
  Proof.
    apply path_nattrans; intro m. apply path_forall; intro z. cbn. apply (ap (e_uf m)).
    refine ((pagree_join_r end_tube end_cap pagree_end m z.1 (cof_holds ψ z) _)^ @ _).
    exact (pfam_ap b (inst_eq r r' z.1 (cof_holds ψ z))^ _ _).
  Qed.

  (** On [φ], [E(r)] is the cap at [r]. *)
  Lemma tube_end_tm_cap
    : nattrans_comp (cl_end line (dt r)) (upart xn t) = nattrans_comp (incl φ) cap_end_tm.
  Proof.
    apply path_nattrans; intro m. apply path_forall; intro z. cbn. apply (ap (e_uf m)).
    refine (pfam_ap t (inst_lift r z.1) _
              (transport (fun g => ds_holds φ g) (end_wk_path r z.1)^ (cof_holds φ z)) @ _).
    exact (a m _ _ (end_holds r z.1)).
  Qed.

  Local Notation tube_end_ty := (tube_end_ty U0 El0 cofc El_cofc U El uf e_uf xn t).

  Lemma ucomp_ty_tube : psh_ty_mor U0 El0 cart_cube (restr_mono in_l) ucomp_ty = tube_end_ty r'.
  Proof.
    refine (psh_ty_mor_comp _ _ _ @ _ @ (psh_ty_mor_comp _ _ _)^).
    exact (ap (fun s => psh_ty_mor U0 El0 cart_cube s (fib_el U0 El0)) ucomp_tm_tube).
  Qed.

  Lemma ucomp_ty_cap
    : psh_ty_mor U0 El0 cart_cube (restr_mono in_r) ucomp_ty
      = psh_ty_mor U0 El0 cart_cube (incl ψ) cap_end_ty.
  Proof.
    refine (psh_ty_mor_comp _ _ _ @ _ @ (psh_ty_mor_comp _ _ _)^).
    exact (ap (fun s => psh_ty_mor U0 El0 cart_cube s (fib_el U0 El0)) ucomp_tm_cap).
  Qed.

  Lemma tube_end_ty_cap : tube_end_ty r = psh_ty_mor U0 El0 cart_cube (incl φ) cap_end_ty.
  Proof.
    refine (psh_ty_mor_comp _ _ _ @ _ @ (psh_ty_mor_comp _ _ _)^).
    exact (ap (fun s => psh_ty_mor U0 El0 cart_cube s (fib_el U0 El0)) tube_end_tm_cap).
  Qed.

End UnivCompType.
