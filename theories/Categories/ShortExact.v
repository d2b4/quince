(** Short exact sequences. A short exact sequence
    [0 -> x -> y -> z -> 0] is a monic [f] and an epi [g], exact at
    [y]. If [f] is monic and exact with [g], its factorisation through
    the kernel of [g] is monic and epi, hence an isomorphism, so [f] is
    itself a kernel of [g]. If [g] is epi and exact with [f], it is the
    cokernel of its kernel, and the maps vanishing on [f] are those
    vanishing on the kernel, so [g] is a cokernel of [f]. Conversely a
    kernel is exact with its morphism, so a kernel of an epi gives a
    short exact sequence.

    Translated from UniMath CategoryTheory.ShortExactSequences
    ([ShortExact], [ShortShortExact_isKernel], [ShortShortExact_Cokernel],
    [make_ShortShortExact_isKernel]; the module names no author) into
    the Coq-HoTT foundation, over the exactness of [Exact]. UniMath's
    [ShortShortExact_isKernel] makes the image of [f] a kernel of [g],
    and its [ShortShortExact_Cokernel] makes the cokernel of the kernel
    of [g] a cokernel of [f]; here [f] is monic and [g] epi, so they
    are [f] and [g] themselves.

    Contents:
    1. Short exact sequences
    2. The monic is a kernel, the epi a cokernel
    3. Kernels of epis

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.ShortExactSequences;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1056 upstream lines;
    reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Iso ZeroObject MonicEpi Kernel Cokernel
  Preadditive Additive Abelian Exact.

Section ShortExact.

  Context (A : Abelian) {x y z : A} (f : hom x y) (g : hom y z).

  Local Notation Z := (ad_zero A).
  Local Notation K := (ab_ker A g).

  (** * 1. Short exact sequences *)

  Record ShortExact := {
    se_monic : IsMonic f ;
    se_epi : IsEpi g ;
    se_exact : IsExact A f g }.

  (** * 2. The monic is a kernel, the epi a cokernel *)

  Section Monic.

    Context (m : IsMonic f) (E : IsExact A f g).

    Local Notation e := (ker_in K f (exact_zero E)).

    Lemma ismonic_exact_factor : IsMonic e.
    Proof. apply (ismonic_cancel e (ker_arrow K)). rewrite ker_beta. exact m. Qed.

    Local Notation i := (monic_epi_isiso A e ismonic_exact_factor (exact_epi E)).

    Lemma exact_factor_inv : cat_comp (iso_inv i) f = ker_arrow K.
    Proof.
      refine (ap (cat_comp _) (ker_beta K f _)^ @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w _) (iso_retr i) @ id_left _).
    Qed.

    Lemma exact_factor_beta {w : A} (h : hom w y) (p : cat_comp h g = zero_arrow Z w z)
      : cat_comp (cat_comp (ker_in K h p) (iso_inv i)) f = h.
    Proof. exact (assoc' _ _ _ @ ap (cat_comp _) exact_factor_inv @ ker_beta K h p). Qed.

    Theorem iskernel_exact_monic : IsKernel Z g f.
    Proof.
      split; [exact (exact_zero E) |]. intros w h p.
      apply (Build_Contr _ (cat_comp (ker_in K h p) (iso_inv i); exact_factor_beta h p)).
      intros [h' q]. apply path_sigma_hprop. apply m. exact (exact_factor_beta h p @ q^).
    Qed.

  End Monic.

  Theorem iscokernel_exact_epi (ge : IsEpi g) (E : IsExact A f g) : IsCokernel Z f g.
  Proof.
    split; [exact (exact_zero E) |]. intros w h p.
    apply (snd (ab_epi_cokernel A g ge) w h). apply (exact_epi E).
    refine (assoc _ _ _ @ ap (fun v => cat_comp v h) (ker_beta K f _) @ p @ _).
    exact (zero_arrow_comp_r Z _)^.
  Qed.

  Definition se_kernel (S : ShortExact) : Kernel Z g
    := {| ker_ob := x ; ker_arrow := f ; ker_is := iskernel_exact_monic (se_monic S) (se_exact S) |}.

  Example se_kernel_arrow (S : ShortExact) : ker_arrow (se_kernel S) = f := idpath.

  Definition se_cokernel (S : ShortExact) : Cokernel Z f
    := {| coker_ob := z ; coker_arrow := g ;
          coker_is := iscokernel_exact_epi (se_epi S) (se_exact S) |}.

  Example se_cokernel_arrow (S : ShortExact) : coker_arrow (se_cokernel S) = g := idpath.

  (** * 3. Kernels of epis *)

  Theorem exact_iskernel (hk : IsKernel Z g f) : IsExact A f g.
  Proof.
    refine {| exact_zero := fst hk ; exact_epi := _ |}.
    exact (isepi_iso (iso_kernel {| ker_ob := x ; ker_arrow := f ; ker_is := hk |} K)).
  Qed.

  Definition short_exact_kernel (hk : IsKernel Z g f) (ge : IsEpi g) : ShortExact
    := {| se_monic := ismonic_ker_arrow Z g {| ker_ob := x ; ker_arrow := f ; ker_is := hk |} ;
          se_epi := ge ; se_exact := exact_iskernel hk |}.

  Example short_exact_kernel_epi (hk : IsKernel Z g f) (ge : IsEpi g)
    : se_epi (short_exact_kernel hk ge) = ge := idpath.

End ShortExact.

Arguments se_monic {A x y z f g} _.
Arguments se_epi {A x y z f g} _.
Arguments se_exact {A x y z f g} _.

Lemma isepi_zero_to {C : PreCategory} (Z : ZeroObject C) (a : C) : IsEpi (zero_to Z a).
Proof. intros w h k _. exact (zero_from_unique Z h k). Qed.

Definition short_exact_id (A : Abelian) (a : A) : ShortExact A (cat_id a) (zero_to (ad_zero A) a)
  := {| se_monic := ismonic_id a ; se_epi := isepi_zero_to _ a ;
        se_exact := fst (isepi_exact A (cat_id a)) (isepi_id a) |}.

Example short_exact_id_monic (A : Abelian) (a : A) : se_monic (short_exact_id A a) = ismonic_id a
  := idpath.
