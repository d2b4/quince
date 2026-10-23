(** A reflective subuniverse preserving fibers is a modality; an
    accessible modality whose generators have connected path spaces is
    lex (Anel, Biedermann, Finster and Joyal, "Higher sheaves and
    left-exact localizations of ∞-topoi", arXiv:2101.02791, as upstream
    cites it); and [n]-fold separated types, those whose
    [(n+2)]-fold identity types are modal, are for a lex modality those
    whose unit is an [n]-truncated map.

    Re-proved from Coq-HoTT Modalities.Lex (lines 339-445), with
    upstream's definitions and proofs.

    Contents:
    1. Lex reflective subuniverses
    2. Lexness via generators
    3. n-fold separation

    Layer: SyntheticHomotopy.
    Dependencies: LexModality, LexCharacterize, SeparatedTypes,
    SeparatedReflection; HoTT Basics, Types, HFiber, Limits.Pullback,
    Factorization, Truncations.Core, Modalities (Modality, Accessible,
    Localization, Descent).

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import HFiber Limits.Pullback Factorization Truncations.Core.
From HoTT Require Import Modalities.Modality Modalities.Accessible
  Modalities.Localization Modalities.Descent.
From Quince.SyntheticHomotopy Require Import SeparatedTypes SeparatedReflection
  LexModality LexCharacterize.

Local Open Scope path_scope.
Local Open Scope subuniverse_scope.

(** * 1. Lex reflective subuniverses *)

(** A reflective subuniverse that preserves fibers is in fact a modality
    (and hence lex). *)
Definition ismodality_isequiv_O_functor_hfiber (O : ReflectiveSubuniverse)
           (H : forall {A B : Type} (f : A -> B) (b : B),
               IsEquiv (O_functor_hfiber O f b))
  : IsModality O.
Proof.
  intros A'; rapply reflectsD_from_inO_sigma.
  intros B B_inO.
  pose (A := O A').
  pose (g := O_rec pr1 : O {x : A & B x} -> A).
  transparent assert (p : (forall x, g (to O _ x) = x.1)).
  { intros x; subst g; apply O_rec_beta. }
  apply inO_isequiv_to_O.
  apply isequiv_contr_map; intros x.
  snrefine (contr_equiv' _ (hfiber_hfiber_compose_map _ g x)).
  apply contr_map_isequiv.
  unfold hfiber_compose_map.
  transparent assert (h : (hfiber (@pr1 A B) (g x) <~> hfiber g (g x))).
  { refine (_ oE equiv_to_O O _).
    refine (_ oE Build_Equiv _ _
              (O_functor_hfiber O (@pr1 A B) (g x)) _).
    unfold hfiber.
    apply equiv_functor_sigma_id. intros y; cbn.
    refine (_ oE (equiv_moveR_equiv_V _ _)).
    apply equiv_concat_l.
    apply moveL_equiv_V.
    unfold g, O_functor.
    revert y; apply O_indpaths; intros [a q]; cbn.
    refine (_ @ (O_rec_beta _ _)^).
    apply ap, O_rec_beta. }
  refine (isequiv_homotopic (h oE equiv_hfiber_homotopic _ _ p (g x)) _).
  intros [[a b] q]; cbn. clear h.
  unfold O_functor_hfiber.
  rewrite O_rec_beta.
  unfold functor_sigma; cbn.
  refine (path_sigma' _ 1 _).
  rewrite O_indpaths_beta; cbn.
  unfold moveL_equiv_V, moveR_equiv_V.
  Open Scope long_path_scope.
  Local Opaque eissect. (* work around bug 4533 *)
  (* Even though https://github.com/coq/coq/issues/4533 is closed, this is
     still needed. *)
  rewrite !ap_pp, !concat_p_pp, !ap_V.
  unfold to_O_natural.
  rewrite concat_pV_p.
  subst p.
  rewrite concat_pp_V.
  rewrite concat_pp_p; apply moveR_Vp.
  rewrite <- !(ap_compose (to O A) (to O A)^-1).
  rapply @concat_A1p.
  Local Transparent eissect. (* work around bug 4533 *)
  Close Scope long_path_scope.
Qed.

(** * 2. Lexness via generators *)

(** Here the characterization of when an accessible presentation yields a
    lex modality from Anel-Biederman-Finster-Joyal ("Higher Sheaves and
    Left-Exact Localizations of ∞-Topoi", arXiv:2101.02791): it's enough for
    path spaces of the generators to be connected. *)
Definition lex_gen `{Univalence} (O : Modality) `{IsAccModality O}
           (lexgen : forall (i : ngen_indices (acc_ngen O)) (x y : ngen_type (acc_ngen O) i),
               IsConnected O (x = y))
  : Lex O.
Proof.
  srapply lex_from_inO_typeO; [ exact _ | intros i ].
  rapply ooextendable_TypeO_from_extension; intros P; srefine (_;_).
  1:intros; exists (forall x, P x); exact _.
  assert (wc : forall y z, P y <~> P z).
  { intros y z.
    (** Here we use the hypothesis [lexgen] (typeclass inference finds it
        automatically). *)
    exact (pr1 (isconnected_elim O _ (@equiv_transport _ P y z))). }
  intros x; apply path_TypeO, path_universe_uncurried.
  refine (equiv_adjointify (fun f => f x) (fun u y => wc x y ((wc x x)^-1 u)) _ _).
  - intros u; apply eisretr.
  - intros f; apply path_forall; intros y; apply moveR_equiv_M.
    destruct (isconnected_elim O _ (fun y => (wc x y)^-1 (f y))) as [z p].
    exact (p x @ (p y)^).
Defined. (* data: the descent data *)

(** * 3. n-fold separation *)

(** A type is [n]-[O]-separated, for n >= -2, if all its (n+2)-fold iterated
    identity types are [O]-modal.  Inductively, this means that it is
    (-2)-O-separated if it is O-modal, and (n+1)-O-separated if its identity
    types are n-O-separated. *)
Fixpoint nSep (n : trunc_index) (O : Subuniverse) : Subuniverse
  := match n with
     | -2 => O
     | n.+1 => Sep (nSep n O)
     end.

(** The reason for indexing this notion by a [trunc_index] rather than a
    [nat] is that when O is lex, a type is n-O-separated if and only if its
    O-unit is an n-truncated map. *)
Definition nsep_iff_trunc_to_O (n : trunc_index) (O : Modality) `{Lex O} (A : Type)
  : In (nSep n O) A <-> IsTruncMap n (to O A).
Proof.
  revert A; induction n as [|n IHn]; intros A; split; intros ?.
  - apply contr_map_isequiv; rapply isequiv_to_O_inO.
  - exact (inO_equiv_inO (O A) (to O A)^-1).
  - apply istruncmap_from_ap; intros x y.
    pose (i := fst (IHn (x = y)) _).
    apply istruncmap_mapinO_tr, (mapinO_homotopic _ _ (equiv_path_O_to_O O x y)).
  - intros x y.
    apply (snd (IHn (x = y))).
    pose (i := istruncmap_ap n (to O A) x y).
    apply mapinO_tr_istruncmap in i.
    apply istruncmap_mapinO_tr, (mapinO_homotopic _ ((equiv_path_O O x y)^-1 o (@ap _ _ (to O A) x y))).
    { intros p; apply moveR_equiv_V; symmetry; apply equiv_path_O_to_O. }
    pose mapinO_isequiv. (* This speeds up the next line. *)
    rapply mapinO_compose.
Qed.

(** [(-2)]-fold separation is being modal, [(-1)]-fold separation is
    separation. *)
Example nSep_minus_two (O : Subuniverse) : nSep (-2) O = O
  := idpath.

Example nSep_minus_one (O : Subuniverse) : nSep (-1) O = Sep O
  := idpath.
