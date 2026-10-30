(** Factorisations through coequalizers of kernel pairs. A choice of a
    coequalizer for the kernel pair of every morphism
    ([KernelPairCoequalizers]) factors [u : a -> c] as the coequalizer
    [e] of its kernel pair, a regular epi, followed by the comparison
    [m] out of it ([kp_mono]). When regular epis are stable under the
    chosen pullbacks, [m] is monic ([ismonic_kp_mono]): the map from
    [u]'s kernel pair to [m]'s over [e · m = u] is epi
    ([isepi_kernel_pair_map]), and it carries the two projections of
    [u]'s kernel pair, which [e] identifies, to those of [m]'s, which are
    therefore equal. So every morphism has a regular-epi/mono
    factorisation ([kernel_pair_factorisation]), and a terminal object,
    pullbacks, coequalizers of kernel pairs and pullback-stable regular
    epis make a regular category ([regular_of_kernel_pairs]). In sets
    the coequalizer of a kernel pair is the subset of points merely hit
    ([hset_kernel_pair_coequalizers]).

    Translated from UniMath CategoryTheory.RegularAndExact.RegularCategory,
    sections 1 and 4 ([coeqs_of_kernel_pair], [regular_epi_mono_factorization],
    [regular_epi_mono_factorization_is_regular_is_monic]), by Niels van der
    Weide, into the Coq-HoTT foundation. Coequalizers are chosen for the
    chosen kernel pairs only, as the record [CoequalizerOf]; upstream's
    [is_regular_category] becomes [regular_of_kernel_pairs], through
    [regular_of_factorisations]. Comparing coequalizers over two
    retracting pairs ([iscoequalizer_compare]) and the sets section are
    original.

    Contents:
    1. Chosen coequalizers of kernel pairs
    2. The factorisation
    3. Regular categories
    4. Sets

    Layer: Logic.
    Dependencies: Subobject, SubobjectPullback, RegularCategory,
    RegularEpi, RegularImage, KernelPair; Categories Category, MonicEpi,
    Equalizer, Coequalizer, Terminal; Hierarchy Operations; HoTT Basics,
    Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Categories Require Import Category MonicEpi Equalizer Coequalizer Terminal.
From Quince.Logic Require Import Subobject SubobjectPullback RegularCategory RegularEpi
  RegularImage KernelPair.

(** * 1. Chosen coequalizers of kernel pairs *)

Record CoequalizerOf {C : PreCategory} {a b : C} (f g : hom a b) := {
  coeq_ob : C ;
  coeq_map : hom b coeq_ob ;
  coeq_iscoequalizer : IsCoequalizer f g coeq_map }.

Arguments Build_CoequalizerOf {C a b f g} coeq_ob coeq_map coeq_iscoequalizer.
Arguments coeq_ob {C a b f g} _.
Arguments coeq_map {C a b f g} _.
Arguments coeq_iscoequalizer {C a b f g} _.

(** A coequalizer of the chosen kernel pair of every morphism. *)
Definition KernelPairCoequalizers {C : PreCategory} (PB : Pullbacks C) : Type
  := forall (a b : C) (u : hom a b),
       CoequalizerOf (pb_pr1 (PB _ _ _ u u)) (pb_pr2 (PB _ _ _ u u)).

Example kernelpaircoequalizers_unfold {C : PreCategory} (PB : Pullbacks C)
  (KC : KernelPairCoequalizers PB) {a b : C} (u : hom a b)
  : IsCoequalizer (pb_pr1 (PB _ _ _ u u)) (pb_pr2 (PB _ _ _ u u)) (coeq_map (KC a b u))
  := coeq_iscoequalizer (KC a b u).

(** A coequalizer of one pair coequalizes another that maps to it and
    back, over both morphisms of each pair. *)
Lemma iscoequalizer_compare {C : PreCategory} {w w' a Q : C} {g1 g2 : hom w a}
  {g1' g2' : hom w' a} {q : hom a Q} (t : hom w w') (s : hom w' w)
  (p1 : cat_comp t g1' = g1) (p2 : cat_comp t g2' = g2)
  (r1 : cat_comp s g1 = g1') (r2 : cat_comp s g2 = g2')
  : IsCoequalizer g1' g2' q -> IsCoequalizer g1 g2 q.
Proof.
  intro E. split.
  - refine (ap (fun z => cat_comp z q) p1^ @ assoc' _ _ _ @ _).
    refine (ap (cat_comp t) (fst E) @ assoc _ _ _ @ _).
    exact (ap (fun z => cat_comp z q) p2).
  - intros c k e. apply (snd E c k).
    refine (ap (fun z => cat_comp z k) r1^ @ assoc' _ _ _ @ _).
    refine (ap (cat_comp s) e @ assoc _ _ _ @ _).
    exact (ap (fun z => cat_comp z k) r2).
Qed.

(** * 2. The factorisation *)

Section Factorisation.

  Context {C : PreCategory} (PB : Pullbacks C) (KC : KernelPairCoequalizers PB)
    {a c : C} (u : hom a c).

  Let K := PB _ _ _ u u.
  Let Q := KC a c u.

  (** The coequalizer of [u]'s kernel pair. *)
  Definition kp_epi : hom a (coeq_ob Q) := coeq_map Q.

  Definition isregularepi_kp_epi : IsRegularEpi kp_epi
    := isregularepi_coequalizer (coeq_iscoequalizer Q).

  (** [u] out of the coequalizer of its kernel pair. *)
  Definition kp_mono : hom (coeq_ob Q) c := coeq_out (coeq_iscoequalizer Q) u (pb_square K).

  Definition kp_comm : cat_comp kp_epi kp_mono = u
    := coeq_out_comm (coeq_iscoequalizer Q) u (pb_square K).

  Lemma ismonic_kp_mono (st : RegularEpiPullbackStable PB) : IsMonic kp_mono.
  Proof.
    pose (K' := PB _ _ _ kp_mono kp_mono).
    pose (phi := kernel_pair_map PB kp_epi kp_mono u kp_comm).
    assert (e : pb_pr1 K' = pb_pr2 K').
    { apply (isepi_kernel_pair_map PB kp_epi kp_mono u kp_comm st isregularepi_kp_epi).
      refine (kernel_pair_map_pr1 PB kp_epi kp_mono u kp_comm @ _).
      refine (fst (coeq_iscoequalizer Q) @ _).
      exact (kernel_pair_map_pr2 PB kp_epi kp_mono u kp_comm)^. }
    intros d g1 g2 r.
    refine ((pb_lift_pr1 K' g1 g2 r)^ @ _ @ pb_lift_pr2 K' g1 g2 r).
    exact (ap (cat_comp _) e).
  Qed.

  Definition kernel_pair_factorisation (st : RegularEpiPullbackStable PB)
    : RegEpiMonoFactorisation u
    := Build_RegEpiMonoFactorisation (coeq_ob Q) kp_epi kp_mono isregularepi_kp_epi
         (ismonic_kp_mono st) kp_comm.

End Factorisation.

Example kernel_pair_factorisation_mono {C : PreCategory} (PB : Pullbacks C)
  (KC : KernelPairCoequalizers PB) (st : RegularEpiPullbackStable PB) {a c : C} (u : hom a c)
  : cat_comp (fac_epi (kernel_pair_factorisation PB KC u st))
      (fac_mono (kernel_pair_factorisation PB KC u st)) = u
  := kp_comm PB KC u.

(** * 3. Regular categories *)

(** A terminal object, pullbacks, coequalizers of kernel pairs and
    pullback-stable regular epis. *)
Definition regular_of_kernel_pairs {C : PreCategory} {z : C} (tz : IsTerminal z)
  (PB : Pullbacks C) (KC : KernelPairCoequalizers PB) (st : RegularEpiPullbackStable PB)
  : IsRegular C
  := regular_of_factorisations tz PB (fun a c u => kernel_pair_factorisation PB KC u st) st.

Example regular_of_kernel_pairs_terminal {C : PreCategory} {z : C} (tz : IsTerminal z)
  (PB : Pullbacks C) (KC : KernelPairCoequalizers PB) (st : RegularEpiPullbackStable PB)
  : reg_terminal (regular_of_kernel_pairs tz PB KC st) = z := idpath.

(** * 4. Sets *)

Section Sets.

  Context `{Funext}.

  (** The corestriction of [u] to the points it merely hits coequalizes
      [u]'s kernel pair, which is the kernel pair of the corestriction. *)
  Definition hset_kernel_pair_coequalizers : KernelPairCoequalizers hset_pullbacks.
  Proof.
    intros A B u.
    pose (F := hset_factorisations A B u).
    pose (q := fac_epi F).
    snrefine (Build_CoequalizerOf (C := hset_precategory) (fac_mid F) q _).
    pose (t := (fun v => (v.1; path_sigma_hprop (q (fst v.1)) (q (snd v.1)) v.2))
                 : kernel_pair_hset u -> kernel_pair_hset q).
    pose (s := (fun v => (v.1; ap pr1 v.2)) : kernel_pair_hset q -> kernel_pair_hset u).
    exact (iscoequalizer_compare (C := hset_precategory) (g1' := fun v => fst v.1)
             (g2' := fun v => snd v.1) t s idpath idpath idpath idpath
             (iscoequalizer_hset_surj q (hset_surj_regular_epi q (fac_regular F)))).
  Defined. (* data: the coequalizer is computed with *)

  Definition hset_regular_kernel_pairs : IsRegular hset_precategory
    := regular_of_kernel_pairs (C := hset_precategory) isterminal_unit hset_pullbacks
         hset_kernel_pair_coequalizers hset_regular_epi_pb_stable.

End Sets.

Example hset_kernel_pair_coequalizers_point `{Funext} {A B : HSet} (u : A -> B) (x : A)
  : coeq_map (hset_kernel_pair_coequalizers A B u) x = (u x; tr (x; idpath)) := idpath.
