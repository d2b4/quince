(** Coequalisers of kernel pairs in R(T), the form of regularity in
    Butz's Definition 2.2. If [e] coequalises one kernel pair of its
    own and [m] is monic, then [e] coequalises every kernel pair of
    [e ; m]: such a pair is a kernel pair of [e], and the two pullbacks
    map to each other over the projections
    ([iscoequalizer_kernel_pair_factor], by [iscoequalizer_compare]).
    In R(T), [{φ} : {x̄ | p} → {ȳ | q}] is its corestriction to
    [{ȳ | ∃x̄ φ}], a cover and so the coequaliser of its kernel pair
    (Logic/RegularCoverEpi.v), followed by the monic inclusion; so the
    corestriction coequalises every kernel pair of [{φ}]
    ([iscoequalizer_rt_kernel_pair]). For a class of formulas the image
    depends on a representative, so every kernel pair has a coequaliser
    merely; a choice of them gives R(T) the regular structure of
    [regular_of_kernel_pairs].

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Definition 2.2 (p. 3),
    which asks a regular category for coequalisers of kernel pairs, and
    Proposition 6.3 (p. 29), R(T) regular, whose proof does not mention
    them; Logic/RegularSynRegular.v proves it with regular epi-mono
    factorisations instead.

    Contents:
    1. Kernel pairs of a composite with a monic
    2. Kernel pairs in R(T)
    3. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Categories Require Import Category MonicEpi Equalizer Coequalizer.
From Quince.Logic Require Import Syntax RegularCalculus RegularSynCat RegularTerminal
  RegularPullback RegularMonic RegularCoverEpi RegularSynRegular Subobject RegularImage
  RegularCategory RegularMere KernelPairImage.

(** * 1. Kernel pairs of a composite with a monic *)

Section Factor.

  Context {C : PreCategory} {a i b : C} {e : hom a i} {m : hom i b} {f : hom a b}
    (fe : cat_comp e m = f) (Hm : IsMonic m).

  (** A pair equalised by [e ; m] is equalised by [e]. *)
  Definition kernel_pair_cancel {K : C} {k1 k2 : hom K a} (kf : cat_comp k1 f = cat_comp k2 f)
    : cat_comp k1 e = cat_comp k2 e
    := Hm _ _ _ (assoc' _ _ _ @ ap (cat_comp k1) fe @ kf @ (ap (cat_comp k2) fe)^ @ (assoc' _ _ _)^).

  (** A pair equalised by [e] is equalised by [e ; m]. *)
  Definition kernel_pair_extend {Q : C} {q1 q2 : hom Q a} (qe : cat_comp q1 e = cat_comp q2 e)
    : cat_comp q1 f = cat_comp q2 f
    := (ap (cat_comp q1) fe)^ @ assoc _ _ _ @ ap (fun z => cat_comp z m) qe @ assoc' _ _ _
       @ ap (cat_comp q2) fe.

  Lemma iscoequalizer_kernel_pair_factor {Q K : C} {q1 q2 : hom Q a} {k1 k2 : hom K a}
    (HQ : IsPullback e e q1 q2) (HK : IsPullback f f k1 k2) (Hc : IsCoequalizer q1 q2 e)
    : IsCoequalizer k1 k2 e.
  Proof.
    pose (t := @center _ (snd HQ K k1 k2 (kernel_pair_cancel (fst HK)))).
    pose (s := @center _ (snd HK Q q1 q2 (kernel_pair_extend (fst HQ)))).
    exact (iscoequalizer_compare t.1 s.1 (fst t.2) (snd t.2) (fst s.2) (snd s.2) Hc).
  Qed.

End Factor.

(** * 2. Kernel pairs in R(T) *)

Section Kernel.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence}.

  (** The corestriction of [{φ}] to [{ȳ | ∃x̄ φ}] coequalises every
      kernel pair of [{φ}]. *)
  Theorem iscoequalizer_rt_kernel_pair {a b : rt_ob (Sg := Sg)} (f : rfun T a b) {K : rt_ob}
    {k1 k2 : rt_hom T K a} (HK : @IsPullback (rt_cat T) _ _ _ _ (class_of _ f) (class_of _ f) k1 k2)
    : @IsCoequalizer (rt_cat T) _ _ _ k1 k2 (class_of _ (rfun_image_corestrict T f)).
  Proof.
    exact (iscoequalizer_kernel_pair_factor (C := rt_cat T) (fac_comm (rt_factorisation T f))
             (ismonic_rt_incl T _) (ispullback_rt_pb T _ _) HK
             (iscoequalizer_rt_cover T (rfun_image_corestrict T f) (rd_refl _))).
  Qed.

  (** Every kernel pair of a morphism of R(T) merely has a coequaliser. *)
  Theorem rt_kernel_pair_coequalizer {a b : rt_ob (Sg := Sg)} (u : rt_hom T a b)
    (P : @PullbackOf (rt_cat T) _ _ _ u u)
    : merely (@CoequalizerOf (rt_cat T) _ _ (pb_pr1 P) (pb_pr2 P)).
  Proof.
    revert P. revert u. srapply Quotient_ind_hprop. intros f P.
    exact (tr (Build_CoequalizerOf (C := rt_cat T) _ _ (iscoequalizer_rt_kernel_pair f (pb_ispullback P)))).
  Qed.

  (** With a choice of coequalisers of the chosen kernel pairs, R(T) is
      regular in the form of Butz's Definition 2.2. *)
  Definition rt_regular_kernel_pairs (PB : Pullbacks (rt_cat T)) (KC : KernelPairCoequalizers PB)
    : IsRegular (rt_cat T)
    := regular_of_kernel_pairs (isterminal_rt_top T) PB KC (rm_stable_pb (rt_isregularmere T) PB).

End Kernel.

(** * 3. Examples *)

(** The cancellation is the monic applied to the rewritten square. *)
Example kernel_pair_cancel_unfold {C : PreCategory} {a i b K : C} {e : hom a i} {m : hom i b}
  {f : hom a b} (fe : cat_comp e m = f) (Hm : IsMonic m) {k1 k2 : hom K a}
  (kf : cat_comp k1 f = cat_comp k2 f)
  : kernel_pair_cancel fe Hm kf
    = Hm _ _ _ (assoc' _ _ _ @ ap (cat_comp k1) fe @ kf @ (ap (cat_comp k2) fe)^ @ (assoc' _ _ _)^)
  := idpath.

(** With [m] the identity and [fe] the right unit law. *)
Example kernel_pair_extend_id {C : PreCategory} {a i Q : C} {e : hom a i} {q1 q2 : hom Q a}
  (qe : cat_comp q1 e = cat_comp q2 e)
  : kernel_pair_extend (m := cat_id i) (id_right e) qe
    = (ap (cat_comp q1) (id_right e))^ @ assoc _ _ _ @ ap (fun z => cat_comp z (cat_id i)) qe
      @ assoc' _ _ _ @ ap (cat_comp q2) (id_right e)
  := idpath.

(** The terminal object of the structure is [{· | ⊤}]. *)
Example rt_regular_kernel_pairs_terminal {Sg : FolSig} (T : RegTheory Sg) `{Univalence}
  (PB : Pullbacks (rt_cat T)) (KC : KernelPairCoequalizers PB)
  : reg_terminal (rt_regular_kernel_pairs T PB KC) = rt_top := idpath.
