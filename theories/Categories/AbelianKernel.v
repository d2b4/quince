(** Monics with zero kernel, epis with zero cokernel. The arrow out of
    the zero object is a kernel of every monic: a map [h] with
    [h · f = 0] is zero, since [f] is monic, so it factors uniquely
    through the zero object. Dually the arrow into the zero object is a
    cokernel of every epi. An object isomorphic to a zero object is
    zero. In a preadditive precategory the converse holds: if the zero
    object is a kernel of [f] then every [g] with [g · f = 0] factors
    through it and vanishes, so [f] is monic. In an abelian precategory
    a morphism is therefore monic exactly when its chosen kernel object
    is zero, and epi exactly when its chosen cokernel object is.

    Translated from UniMath CategoryTheory.Abelian
    ([MonicKernelZero_isKernel], [MonicKernelZero],
    [EpiCokernelZero_isCokernel], [EpiCokernelZero],
    [KernelZeroisMonic], [CokernelZeroisEpi]; the module names no
    author) into the Coq-HoTT foundation. UniMath proves that a zero
    kernel makes a morphism monic through coequalizers; here the
    groups of morphisms give it directly, through [ismonic_vanish].

    Contents:
    1. Objects isomorphic to a zero object
    2. The zero object as a kernel of a monic and a cokernel of an epi
    3. Zero kernels in a preadditive precategory
    4. Zero kernels in an abelian precategory

    Layer: Categories.
    Dependencies: Category, Iso, ZeroObject, MonicEpi, Kernel, Cokernel,
    Preadditive, PreadditiveKernel, Additive, Abelian; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Iso ZeroObject MonicEpi Kernel Cokernel
  Preadditive PreadditiveKernel Additive Abelian.

(** * 1. Objects isomorphic to a zero object *)

Lemma iszero_iso {C : PreCategory} {z w : C} (hz : IsZero z) (i : Iso w z) : IsZero w.
Proof.
  split.
  - intro b. apply (Build_Contr _ (cat_comp (iso_mor i) (@center _ (fst hz b)))). intro h.
    refine (ap (cat_comp (iso_mor i)) (@path_contr _ (fst hz b) _ (cat_comp (iso_inv (iso_is_iso i)) h))
            @ assoc _ _ _ @ _).
    exact (ap (fun x => cat_comp x h) (iso_sect (iso_is_iso i)) @ id_left h).
  - intro a. apply (Build_Contr _ (cat_comp (@center _ (snd hz a)) (iso_inv (iso_is_iso i)))).
    intro h. refine (ap (fun x => cat_comp x _) (@path_contr _ (snd hz a) _ (cat_comp h (iso_mor i)))
                     @ assoc' _ _ _ @ _).
    exact (ap (cat_comp h) (iso_sect (iso_is_iso i)) @ id_right h).
Qed.

(** * 2. The zero object as a kernel of a monic and a cokernel of an epi *)

Section ZeroKernel.

  Context {C : PreCategory} (Z : ZeroObject C) {a b : C} (f : hom a b).

  Lemma iskernel_zero_monic (m : IsMonic f) : IsKernel Z f (zero_from Z a).
  Proof.
    split.
    - exact (zero_from_unique Z _ _).
    - intros w h p. pose (q := m w h _ (p @ (zero_arrow_comp_l Z f)^)).
      apply (Build_Contr _ (zero_to Z w; q^)). intros [h' r].
      apply path_sigma_hprop. exact (zero_to_unique Z _ _).
  Defined.

  Definition zero_kernel (m : IsMonic f) : Kernel Z f
    := {| ker_ob := zero_ob Z ; ker_arrow := zero_from Z a ; ker_is := iskernel_zero_monic m |}.

  Example zero_kernel_ob (m : IsMonic f) : ker_ob (zero_kernel m) = zero_ob Z := idpath.

  Lemma iscokernel_zero_epi (e : IsEpi f) : IsCokernel Z f (zero_to Z b).
  Proof.
    split.
    - exact (zero_to_unique Z _ _).
    - intros w h p. pose (q := e w h _ (p @ (zero_arrow_comp_r Z f)^)).
      apply (Build_Contr _ (zero_from Z w; q^)). intros [h' r].
      apply path_sigma_hprop. exact (zero_from_unique Z _ _).
  Defined.

  Definition zero_cokernel (e : IsEpi f) : Cokernel Z f
    := {| coker_ob := zero_ob Z ; coker_arrow := zero_to Z b ; coker_is := iscokernel_zero_epi e |}.

  Example zero_cokernel_ob (e : IsEpi f) : coker_ob (zero_cokernel e) = zero_ob Z := idpath.

End ZeroKernel.

(** * 3. Zero kernels in a preadditive precategory *)

Section PreadditiveZeroKernel.

  Context {C : PreCategory} {padd : forall a b : C, hom a b -> hom a b -> hom a b}
    {pzero : forall a b : C, hom a b} {pneg : forall a b : C, hom a b -> hom a b}
    `{!IsPreadditive C padd pzero pneg} (Z : ZeroObject C) {a b : C} (f : hom a b).

  Theorem ismonic_iskernel_zero : IsMonic f <-> IsKernel Z f (zero_from Z a).
  Proof.
    split; [exact (iskernel_zero_monic Z f) |]. intro hk.
    apply (snd (ismonic_vanish f)). intros z g p.
    pose (p' := p @ (zero_arrow_unit Z z b)^).
    exact ((@center _ (snd hk z g p')).2^ @ zero_arrow_eq Z _ _ @ zero_arrow_unit Z z a).
  Qed.

  Theorem isepi_iscokernel_zero : IsEpi f <-> IsCokernel Z f (zero_to Z b).
  Proof.
    split; [exact (iscokernel_zero_epi Z f) |]. intro hk.
    apply (snd (isepi_vanish f)). intros z g p.
    pose (p' := p @ (zero_arrow_unit Z a z)^).
    exact ((@center _ (snd hk z g p')).2^ @ zero_arrow_eq Z _ _ @ zero_arrow_unit Z b z).
  Qed.

End PreadditiveZeroKernel.

(** * 4. Zero kernels in an abelian precategory *)

Section AbelianZeroKernel.

  Context (A : Abelian) {a b : A} (f : hom a b).

  Local Notation Z := (ad_zero A).
  Local Notation K := (ab_ker A f).
  Local Notation Q := (ab_coker A f).

  Theorem ismonic_ker_zero : IsMonic f <-> IsZero (ker_ob K).
  Proof.
    split.
    - intro m. exact (iszero_iso (zero_is Z) (iso_kernel K (zero_kernel Z f m))).
    - intro hz. pose (Z' := Build_ZeroObject A (ker_ob K) hz).
      apply (snd (ismonic_vanish (padd := pa_add A) (pzero := pa_zero A) (pneg := pa_neg A) f)).
      intros z g p. pose (p' := p @ (zero_arrow_unit Z z b)^).
      refine ((ker_beta K g p')^ @ _).
      refine (zero_arrow_eq Z' (ker_in K g p') (ker_arrow K) @ _).
      exact (zero_arrows_agree Z' Z z a @ zero_arrow_unit Z z a).
  Qed.

  Theorem isepi_coker_zero : IsEpi f <-> IsZero (coker_ob Q).
  Proof.
    split.
    - intro e. exact (iszero_iso (zero_is Z) (iso_cokernel Q (zero_cokernel Z f e))).
    - intro hz. pose (Z' := Build_ZeroObject A (coker_ob Q) hz).
      apply (snd (isepi_vanish (padd := pa_add A) (pzero := pa_zero A) (pneg := pa_neg A) f)).
      intros z g p. pose (p' := p @ (zero_arrow_unit Z a z)^).
      refine ((coker_beta Q g p')^ @ _).
      refine (zero_arrow_eq Z' (coker_arrow Q) (coker_out Q g p') @ _).
      exact (zero_arrows_agree Z' Z b z @ zero_arrow_unit Z b z).
  Qed.

End AbelianZeroKernel.
