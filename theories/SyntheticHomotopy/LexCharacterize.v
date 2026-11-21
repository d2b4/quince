(** Characterizations of lex modalities: each of several properties from
    Theorem 3.1 of Rijke, Shulman and Spitters (RSS), "Modalities in
    homotopy type theory", arXiv:1706.07526v6, read in that version,
    implies that a modality is lex, as does the universe
    of modal types being modal (Theorem 3.11 (iii)). Items (i), (iii),
    (iv), (vii), (xi) and (xiii) are proved to imply lexness, pp. 44-45;
    (xi), 2-out-of-3 for connected maps, is assumed only as left
    cancellation, a weaker hypothesis. The other items' implications are
    not proved here.

    Re-proved from Coq-HoTT Modalities.Lex (lines 207-338), with
    upstream's definitions and proofs.

    Contents:
    1. Equivalent characterizations of lex-ness

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Modalities.Lex (lines 207–338); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 122 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import HFiber Limits.Pullback Factorization.
From HoTT Require Import Modalities.Modality Modalities.Accessible
  Modalities.Localization Modalities.Descent.
From Quince.SyntheticHomotopy Require Import LexModality.

Local Open Scope path_scope.
Local Open Scope subuniverse_scope.

(** * 1. Equivalent characterizations of lex-ness *)

(** We will not prove that *all* of the above properties from RSS Theorem
    3.1 are equivalent to lex-ness, but we will do it for some of them. *)

Section ImpliesLex.
  Context {O : Modality}.

  (** RSS 3.1 (xiii) implies lexness *)
  Definition lex_from_modal_over_connected_isconst
             (H : forall (A : Type) (A_isC : IsConnected O A)
                         (P : A -> Type) (P_inO : forall x, In O (P x)),
                 {Q : Type & In O Q * forall x, Q <~> P x})
    : Lex O.
  Proof.
    intros A; unshelve econstructor; intros P P_inO.
    all:pose (Q := fun z:O A => H (hfiber (to O A) z) _ (P o pr1) _).
    - exact (fun z => (Q z).1).
    - exact (fun z => fst (Q z).2).
    - intros x; cbn.
      exact (snd (Q (to O A x)).2 (x;1)).
  Defined. (* data: the descent data *)

  (** RSS 3.11 (iii), the universe is modal, implies lex-ness *)
  Definition lex_from_inO_typeO `{IsAccRSU O} `{In (lift_accrsu O) (Type_ O)}
    : Lex O.
  Proof.
    exact (O_lex_leq_inO_TypeO O O).
  Defined. (* data: the descent data *)

  (** RSS Theorem 3.1 (xi) implies lex-ness; only its left cancellation
      of connected maps is assumed *)
  Definition lex_from_cancelL_conn_map
             (cancel : forall {Y X Z : Type} (f : Y -> X) (g : X -> Z),
                 (IsConnMap O (g o f)) -> (IsConnMap O g)
                 -> IsConnMap O f)
    : Lex O.
  Proof.
    apply lex_from_modal_over_connected_isconst; intros.
    exists (O {x:A & P x}); split; [ exact _ | intros x; symmetry ].
    refine (Build_Equiv _ _ (fun p => to O _ (x ; p)) _).
    nrefine (isequiv_conn_map_ino O _). 1-2:exact _.
    revert x; apply conn_map_fiber.
    nrefine (cancel _ _ _ _ (fun z:{x:A & O {x : A & P x}} => z.2) _ _).
    1: clear cancel; exact _.
    intros z.
    refine (isconnected_equiv' O A _ _).
    unfold hfiber.
    refine (equiv_adjointify (fun x => ((x ; z) ; 1))
                             (fun y => y.1.1) _ _).
    - intros [[x y] []]; reflexivity.
    - intros x; reflexivity.
  Defined. (* data: the descent data *)

  (** RSS Theorem 3.1 (iii) implies lex-ness *)
  Definition lex_from_conn_map_lex
             (H : forall A B (f : A -> B),
                 (IsConnected O A) -> (IsConnected O B) ->
                 IsConnMap O f)
    : Lex O.
  Proof.
    apply lex_from_cancelL_conn_map.
    intros Y X Z f g gfc gc x.
    pose (h := @functor_hfiber Y Z X Z (g o f) g f idmap (fun a => 1%path)).
    assert (cc := H _ _ (h (g x)) (gfc (g x)) (gc (g x))).
    refine (isconnected_equiv' O _ _ (cc (x;1))).
    unfold hfiber.
    subst h; unfold functor_hfiber, functor_sigma; cbn.
    refine (_ oE (equiv_sigma_assoc _ _)^-1).
    apply equiv_functor_sigma_id; intros y; cbn.
    refine (_ oE (equiv_functor_sigma_id _)).
    2:intros; symmetry; apply equiv_path_sigma.
    cbn.
    refine (_ oE equiv_sigma_symm _).
    apply equiv_sigma_contr; intros p.
    destruct p; cbn.
    refine (contr_equiv' { p : g (f y) = g (f y) & p = 1%path } _).
    apply equiv_functor_sigma_id; intros p; cbn.
    apply equiv_concat_l.
    exact (concat_1p _ @ ap_idmap _).
  Defined. (* data: the descent data *)

  (** RSS Theorem 3.1 (i) implies lex-ness *)
  Definition lex_from_isconnected_paths
             (H : forall (A : Type) (Ac : IsConnected O A) (x y : A),
                 IsConnected O (x = y))
    : Lex O.
  Proof.
    apply lex_from_conn_map_lex.
    intros A B f Ac Bc c.
    rapply isconnected_sigma.
  Defined. (* data: the descent data *)

  (** RSS Theorem 3.1 (iv) implies lex-ness *)
  Definition lex_from_isequiv_ismodal_isconnected_types
             (H : forall A B (f : A -> B),
                 (IsConnected O A) -> (IsConnected O B) ->
                 (MapIn O f) -> IsEquiv f)
    : Lex O.
  Proof.
    apply lex_from_conn_map_lex.
    intros A B f AC BC.
    apply (conn_map_homotopic O _ _ (fact_factors (image O f))).
    apply conn_map_compose; [ exact _ | ].
    apply conn_map_isequiv.
    apply H; [ | exact _ | exact _ ].
    apply isconnected_conn_map_to_unit.
    exact (cancelR_conn_map O (factor1 (image O f)) (const_tt _)).
  Defined. (* data: the descent data *)

  (** RSS Theorem 3.1 (vii) implies lex-ness *)
  Definition lex_from_ispullback_connmap_mapino_commsq
             (H : forall {A B C D}
                         (f : A -> B) (g : C -> D) (h : A -> C) (k : B -> D),
                 (IsConnMap O f) -> (IsConnMap O g) ->
                 (MapIn O h) -> (MapIn O k) ->
                 forall (p : k o f == g o h), IsPullback p)
    : Lex O.
  Proof.
    apply lex_from_isequiv_ismodal_isconnected_types.
    intros A B f AC BC fM.
    specialize (H A Unit B Unit (const_tt _) (const_tt _) f idmap _ _ _ _
                  (fun _ => 1)).
    unfold IsPullback, pullback_corec in H.
    refine (isequiv_compose _ (H:=H) (fun x => x.2.1)).
    unfold Pullback.
    refine (isequiv_compose (B:={b:Unit & B})
              (functor_sigma idmap (fun a => pr1))
              pr2).
    refine (isequiv_compose (equiv_sigma_prod0 Unit B) snd).
    exact (equiv_isequiv (prod_unit_l B)).
  Defined. (* data: the descent data *)

End ImpliesLex.

(** A lex modality has connected path types, which give back lexness. *)
Example lex_from_isconnected_paths_lex (O : Modality) `{Lex O} : Lex O
  := lex_from_isconnected_paths (fun A Ac x y => @isconnected_paths O _ A Ac x y).
