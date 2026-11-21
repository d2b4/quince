(** Complexes and exact sequences of groups. Homomorphisms
    [i : A -> B] and [f : B -> C] form a complex when [f ∘ i] is
    constant at the unit, and the complex is exact at [B] when moreover
    every element of the kernel of [f] is merely in the image of [i].
    A complex factors [i] through the kernel of [f] by a homomorphism;
    when [i] is injective and the complex exact, that factorisation is
    an equivalence, an isomorphism of [A] with the kernel. The sequence
    [1 -> A -> B] is a complex for every [f : A -> B], exact exactly
    when [f] is injective; dually [A -> B -> 1] is exact exactly when
    [f] is surjective. So a sequence [1 -> B -> C -> 1] exact at [B]
    and at [C] makes the middle map an equivalence.

    Re-proved from Coq-HoTT Algebra.Groups.ShortExactSequence
    ([grp_cxfib], [grp_iso_cxfib], [grp_iso_cxfib_beta],
    [grp_iscomplex_trivial], [isembedding_isexact],
    [iff_grp_isexact_isembedding], [grp_iso_isexact]) onto the Quince
    tower. Differences: exactness is stated for groups with the
    kernel and image of KernelImage, as the (-1)-truncated exactness
    upstream calls [IsExact (Tr (-1))], not for pointed maps of pointed
    types; so the contractible ends of upstream's statements are the
    trivial group, embeddings of sets are injective maps, and
    [equiv_grp_isexact_kernel] is the iff of section 3 with
    KernelImage's [injective_kernel_trivial], without [Univalence].
    Upstream states [iff_grp_isexact_isembedding] and
    [equiv_grp_isexact_kernel] for pure exactness, [IsExact purely];
    here both are for the (-1)-truncated exactness, for which
    upstream's comment says the first also holds.

    Contents:
    1. Complexes and exactness
    2. The factorisation through the kernel
    3. Exactness at the ends

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Groups.ShortExactSequence;
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 79 upstream lines;
    reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup KernelImage.

Section Exact.

  Context {A B C : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    {opC : C -> C -> C} {eC : C} {invC : C -> C}
    `{!IsGroup opA eA invA} `{!IsGroup opB eB invB} `{!IsGroup opC eC invC}
    (i : A -> B) (f : B -> C) `{!IsGroupHom opA opB i} `{!IsGroupHom opB opC f}.

  (** * 1. Complexes and exactness *)

  Definition IsGroupComplex : Type := forall a, f (i a) = eC.

  Example isgroupcomplex_unfold : IsGroupComplex = forall a, f (i a) = eC := idpath.

  Record IsGroupExact := {
    exact_complex : IsGroupComplex ;
    exact_kernel_image : forall b, kernel (eB := eC) f b -> image i b }.

  (** * 2. The factorisation through the kernel *)

  Local Notation kerf := (kernel (eB := eC) f).

  Definition grp_cxfib (cx : IsGroupComplex) (a : A) : subgroup_carrier kerf := (i a; cx a).

  Example grp_cxfib_pr1 (cx : IsGroupComplex) (a : A) : (grp_cxfib cx a).1 = i a := idpath.

  Global Instance isgrouphom_grp_cxfib (cx : IsGroupComplex)
    : IsGroupHom opA (subgroup_mul kerf) (grp_cxfib cx).
  Proof. constructor. intros x y. apply path_sigma_hprop. exact (grouphom_op i x y). Qed.

  Section Injective.

    Context (inj : forall a a', i a = i a' -> a = a') (ex : IsGroupExact).

    Global Instance isequiv_grp_cxfib : IsEquiv (grp_cxfib (exact_complex ex)).
    Proof.
      apply isequiv_surj_emb.
      - apply BuildIsSurjection. intros [b k].
        refine (Trunc_functor (-1) _ (exact_kernel_image ex b k)).
        intros [a p]. exact (a; path_sigma_hprop (grp_cxfib (exact_complex ex) a) (b; k) p).
      - apply isembedding_isinj_hset. intros a a' p. exact (inj a a' (ap pr1 p)).
    Qed.

    Proposition grp_cxfib_inverse_beta (x : subgroup_carrier kerf)
      : i ((grp_cxfib (exact_complex ex))^-1 x) = x.1.
    Proof. exact (ap pr1 (eisretr (grp_cxfib (exact_complex ex)) x)). Qed.

  End Injective.

End Exact.

(** * 3. Exactness at the ends *)

Section Ends.

  Context {A B : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    `{!IsGroup opA eA invA} `{!IsGroup opB eB invB}
    (f : A -> B) `{!IsGroupHom opA opB f}.

  Definition grp_trivial_rec (t : Unit) : A := eA.

  Definition grp_trivial_corec (b : B) : Unit := tt.

  Example grp_trivial_rec_tt : grp_trivial_rec tt = eA := idpath.

  Example grp_trivial_corec_apply (b : B) : grp_trivial_corec b = tt := idpath.

  Global Instance isgrouphom_grp_trivial_rec : IsGroupHom (fun _ _ : Unit => tt) opA grp_trivial_rec
    := Build_IsGroupHom _ _ _ _ _ (fun _ _ => (monoid_unit_l eA)^).

  Global Instance isgrouphom_grp_trivial_corec : IsGroupHom opB (fun _ _ : Unit => tt) grp_trivial_corec
    := Build_IsGroupHom _ _ opB (fun _ _ : Unit => tt) grp_trivial_corec (fun _ _ => idpath).

  Definition grp_iscomplex_trivial : IsGroupComplex (eC := eB) grp_trivial_rec f
    := fun _ => grouphom_unit f.

  (** [1 -> A -> B] is exact exactly when [f] is injective. *)
  Lemma iff_grp_isexact_injective
    : IsGroupExact (eC := eB) grp_trivial_rec f <-> (forall x y : A, f x = f y -> x = y).
  Proof.
    refine (iff_compose _ (injective_kernel_trivial (eB := eB) f)). split.
    - intros ex x k. refine (Trunc_rec _ (exact_kernel_image _ _ ex x k)).
      intros [t p]. exact p^.
    - intro triv. refine (Build_IsGroupExact _ _ grp_iscomplex_trivial _).
      intros x k. exact (tr (tt; (triv x k)^)).
  Qed.

  (** [A -> B -> 1] is exact exactly when [f] is surjective. *)
  Lemma iff_grp_isexact_surjective
    : IsGroupExact (eC := tt) f grp_trivial_corec <-> IsSurjection f.
  Proof.
    split.
    - intro ex. apply BuildIsSurjection. intro b. exact (exact_kernel_image _ _ ex b idpath).
    - intro s. refine (Build_IsGroupExact (eC := tt) f grp_trivial_corec (fun _ => idpath) _).
      intros b _. exact (@center _ (s b)).
  Qed.

  (** A sequence [1 -> A -> B -> 1] exact at [A] and at [B] makes [f]
      an equivalence. *)
  Theorem isequiv_grp_isexact (exl : IsGroupExact (eC := eB) grp_trivial_rec f)
    (exr : IsGroupExact (eC := tt) f grp_trivial_corec) : IsEquiv f.
  Proof.
    apply isequiv_surj_emb.
    - exact (fst iff_grp_isexact_surjective exr).
    - apply isembedding_isinj_hset. exact (fst iff_grp_isexact_injective exl).
  Qed.

End Ends.

(** The identity of the two-element group is exact on both sides. *)
Example isequiv_grp_isexact_xorb : IsEquiv (idmap : Bool -> Bool)
  := let _ : IsGroup xorb false idmap := abgroup_group (IsAbGroup := isabgroup_xorb) in
     isequiv_grp_isexact (opA := xorb) (opB := xorb) idmap
       (snd (iff_grp_isexact_injective (opA := xorb) (opB := xorb) idmap) (fun _ _ p => p))
       (snd (iff_grp_isexact_surjective idmap) (BuildIsSurjection idmap (fun b => tr (b; idpath)))).
