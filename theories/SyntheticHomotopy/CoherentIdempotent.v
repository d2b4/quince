(** Fully coherent idempotents. Splitting the quasi-idempotent of a
    retract gives back the retract (SplitRetract), so under univalence
    [RetractOf X] is a retract of [QuasiIdempotent X]
    ([retract_retractof_qidem]); likewise the splittings of a fixed map
    [f] are a retract of its quasi-idempotent structures, and the
    splittings inducing a given pre-idempotence witness a retract of
    the quasi-idempotence witnesses extending it. Splitting the
    idempotent of [splitting_retractof_isqidem f] defines
    [IsIdempotent f], the fully
    coherent idempotent structures on [f], of the size of [X], and
    [Idempotent X] is equivalent to [RetractOf X]
    ([equiv_idempotent_retractof]). For the identity, the splittings
    inducing its canonical pre-idempotence witness form a contractible
    type ([contr_splitting_preidem_idmap]), so a quasi-idempotence
    witness on the identity other than [qidem_idmap] is not coherent;
    Coq-HoTT's [Spaces.BAut.Bool.IncoherentIdempotent] constructs one.

    Algebra/Idempotent's [IsIdempotent] is an idempotent element of a
    ring; this one is a coherent idempotent map of a type.

    Adapted from Coq-HoTT (commit fd312335), module Idempotents, lines
    668–845 (sections "Splitting already-split idempotents", from
    [retract_retractof_qidem], "Fully coherent idempotents" and
    "Quasi-idempotents need not be fully coherent"); the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here. Upstream's
    comment cites Lurie's Higher Topos Theory, Corollary 4.4.5.14: in
    the author's version of April 9, 2017 (the 2009 edition), p. 307,
    an idempotent extends to [Idem+] exactly when it has a colimit,
    and by Corollary 4.4.5.7 (p. 305) the functors on [Idem+] are,
    up to a trivial fibration, the retraction diagrams.

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Idempotents (lines 668–845:
    retract_retractof_qidem, splitting_retractof_isqidem,
    Splitting_PreIdempotent, IsIdempotent, Idempotent,
    equiv_idempotent_retractof, contr_splitting_preidem_idmap); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 852 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types HFiber.
From Quince.SyntheticHomotopy Require Import Retract PreIdempotent QuasiIdempotent
  SplitIdempotent SplitRetract.

Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

(** ** Retracts of retracts *)

(** Using these facts, we can show that [RetractOf X] is a retract of [QuasiIdempotent X]. *)

Section RetractOfRetracts.
  Context `{ua : Univalence} {X : Type}.

  Definition retract_retractof_qidem : RetractOf (QuasiIdempotent X).
  Proof.
    refine (Build_RetractOf (QuasiIdempotent X)
                            (RetractOf X)
                            split_idem_retract'
                            qidem_retract _).
    intros R.
    exact (@path_retractof _ _
             (split_idem_retract' (qidem_retract R)) R
             (equiv_split_idem_retract R)
             (equiv_split_idem_retract_retr R)
             (equiv_split_idem_retract_sect R)
             (equiv_split_idem_retract_issect R)).
  Defined. (* data: the retract, which splitting_retractof_isqidem restricts to fibres *)

  (** We have a similar result for splittings of a fixed map [f].  *)
  Definition splitting_retractof_isqidem (f : X -> X)
  : RetractOf { I : IsPreIdempotent f & IsQuasiIdempotent f }.
  Proof.
    simple refine (@equiv_retractof'
              _ (@retractof_equiv'
                   (hfiber quasiidempotent_pr1 f) _ _
                   (retractof_hfiber
                      retract_retractof_qidem quasiidempotent_pr1 retract_idem
                      (fun _ => 1) f))
              (Splitting f) _).
    - refine ((hfiber_fibration f
                  (fun g => { I : IsPreIdempotent g & @IsQuasiIdempotent _ g I }))^-1 oE _).
      unfold hfiber.
      refine (equiv_functor_sigma' (equiv_sigma_assoc _ _)^-1 (fun a => _)); simpl.
      destruct a as [[g I] J]; unfold quasiidempotent_pr1; simpl.
      exact equiv_idmap.
    - simpl.  unfold hfiber, Splitting.
      refine (equiv_functor_sigma_id _);
        intros R; simpl.
      apply equiv_ap10.
  Defined. (* data: the retract whose idempotent IsIdempotent splits *)

  (** And also for splittings of a fixed map that also induce a given witness of pre-idempotency. *)
  Definition Splitting_PreIdempotent (f : PreIdempotent X)
  := { S : Splitting f &
       forall x, ap f (S.2 x)^
                 @ (S.2 (retract_idem S.1 x))^
                 @ ap (retract_sect S.1) (retract_issect S.1 (retract_retr S.1 x))
                 @ S.2 x
                 = (isidem f x) }.

  Definition splitting_preidem_retractof_qidem (f : PreIdempotent X)
  : RetractOf (IsQuasiIdempotent f).
  Proof.
    simple refine (@equiv_retractof'
              _ (@retractof_equiv'
                   (hfiber (@pr1 _ (fun fi => @IsQuasiIdempotent _ fi.1 fi.2)) f) _ _
                   (retractof_hfiber
                      retract_retractof_qidem pr1 preidem_retract
                      _ f))
              (Splitting_PreIdempotent f) _).
    - symmetry; exact (hfiber_fibration f _).
    - intros [[g I] J]; simpl.
      refine (path_sigma' _ 1 _); simpl.
      apply path_forall; intros x; apply split_idem_preidem.
    - simpl; unfold hfiber, Splitting.
      refine (equiv_sigma_assoc _ _ oE _).
      apply equiv_functor_sigma_id; intros R; simpl.
      refine (_ oE (equiv_path_sigma _ _ _)^-1); simpl.
      refine (equiv_functor_sigma' (equiv_ap10 _ _) _); intros H; simpl.
      destruct f as [f I]; simpl in *.
      destruct H; simpl.
      refine (_ oE (equiv_path_forall _ _)^-1);
        unfold pointwise_paths.
      apply equiv_functor_forall_id; intros x; simpl.
      unfold isidem.
      apply equiv_concat_l.
      exact (concat_p1 _ @ concat_1p _).
  Defined. (* data: a retract of the quasi-idempotence witnesses *)

End RetractOfRetracts.

(** ** Fully coherent idempotents *)

(** This gives us a way to define fully coherent idempotents.  By Corollary 4.4.5.14 of *Higher Topos Theory*, if we assume univalence then [RetractOf X] has the correct homotopy type of the type of fully coherent idempotents on [X].  However, its defect is that it raises the universe level.  But now that we've shown that [RetractOf X] is a retract of the type [QuasiIdempotent X], which is of the same size as [X], we can obtain an equivalent type by splitting the resulting idempotent on [QuasiIdempotent X].

For convenience, we instead split the idempotent on splittings of a fixed map [f], and then sum them up to obtain the type of idempotents. *)

Section CoherentIdempotents.
  Context {ua : Univalence}.

  Class IsIdempotent {X : Type} (f : X -> X)
    := is_coherent_idem : split_idem (retract_idem (splitting_retractof_isqidem f)).

  Definition Build_IsIdempotent {X : Type} (f : X -> X)
  : Splitting f -> IsIdempotent f
    := (equiv_split_idem_retract (splitting_retractof_isqidem f))^-1.

  Definition isidem_isqidem {X : Type} (f : X -> X) `{IsQuasiIdempotent _ f}
  : IsIdempotent f
    := Build_IsIdempotent f (split_idem_split f).

  #[export] Instance ispreidem_isidem {X : Type} (f : X -> X)
         `{IsIdempotent _ f} : IsPreIdempotent f.
  Proof.
    refine (split_idem_sect (retract_idem (splitting_retractof_isqidem f)) _).1.
    assumption.
  Defined. (* data: the pre-idempotence witness of a coherent idempotent *)

  #[export] Instance isqidem_isidem {X : Type} (f : X -> X)
         `{IsIdempotent _ f} : @IsQuasiIdempotent X f (ispreidem_isidem f).
  Proof.
    exact (split_idem_sect (retract_idem (splitting_retractof_isqidem f)) _).2.
  Defined. (* data: the quasi-idempotence witness of a coherent idempotent *)

  Definition Idempotent (X : Type) := { f : X -> X & IsIdempotent f }.

  Definition idempotent_pr1 {X : Type} : Idempotent X -> (X -> X) := pr1.
  Coercion idempotent_pr1 : Idempotent >-> Funclass.

  #[export] Instance isidem_idem (X : Type) (f : Idempotent X) : IsIdempotent f
    := f.2.

  (** The above definitions depend on [Univalence].  Technically this is the case by their construction, since they are a splitting of a map that we only know to be idempotent in the presence of univalence.  This map could be defined, and hence "split", without univalence; but also only with univalence do we know that they have the right homotopy type.  Thus univalence is used in two places: concluding (meta-theoretically) from HTT 4.4.5.14 that [RetractOf X] has the right homotopy type, and showing (in the next lemma) that it is equivalent to [Idempotent X].  In the absence of univalence, we don't currently have *any* provably-correct definition of the type of coherent idempotents; it ought to involve an infinite tower of coherences as defined in HTT section 4.4.5.   However, there may be some Yoneda-like meta-theoretic argument which would imply that the above-defined types do have the correct homotopy type without univalence (though almost certainly not without funext). *)

  Definition equiv_idempotent_retractof (X : Type)
  : Idempotent X <~> RetractOf X.
  Proof.
    transitivity ({ f : X -> X & Splitting f }).
    - unfold Idempotent.
      refine (equiv_functor_sigma' (equiv_idmap _) _); intros f; simpl.
      refine (equiv_split_idem_retract (splitting_retractof_isqidem f)).
    - unfold Splitting.
      refine (_ oE equiv_sigma_symm _).
      apply equiv_sigma_contr; intros R.
      apply contr_basedhomotopy.
  Defined. (* data: the equivalence of coherent idempotents with retracts *)

  (** For instance, here is the standard coherent idempotent structure on the identity map. *)
  #[export] Instance isidem_idmap (X : Type@{i})
  : @IsIdempotent@{i i j} X idmap
    := Build_IsIdempotent idmap (splitting_idmap X).

  Definition idem_idmap (X : Type@{i}) : Idempotent@{i i j} X
  := (idmap ; isidem_idmap X).
End CoherentIdempotents.

(** ** Quasi-idempotents need not be fully coherent *)

(** We have shown that every quasi-idempotent can be "coherentified" into a fully coherent idempotent, analogously to how every quasi-inverse can be coherentified into an equivalence.  However, just as for quasi-inverses, not every witness to quasi-idempotency *is itself* coherent.  This is in contrast to a witness of pre-idempotency, which (if it extends to a quasi-idempotent) can itself be extended to a coherent idempotent; this is roughly the content of [split_idem_preidem] and [splitting_preidem_retractof_qidem].

  The key step in showing this is to observe that when [f] is the identity, the retract type [Splitting_PreIdempotent f] of [splitting_preidem_retractof_qidem] is equivalent to the type of types-equivalent-to-[X], and hence contractible. *)

Definition contr_splitting_preidem_idmap {ua : Univalence} (X : Type)
: Contr (Splitting_PreIdempotent (preidem_idmap X)).
Proof.
  refine (contr_equiv' {Y : Type & X <~> Y} _).
  transitivity { S : Splitting (preidem_idmap X) &
                     forall x : X, (retract_issect S.1) (retract_retr S.1 x) = ap (retract_retr S.1) (S.2 x) }.
  1:make_equiv.
  apply equiv_functor_sigma_id; intros [[Y r s eta] ep]; cbn in *.
  apply equiv_functor_forall_id; intros x.
  unfold ispreidem_idmap; simpl.
  rewrite ap_idmap, !concat_pp_p.
  refine (equiv_moveR_Vp _ _ _ oE _).
  rewrite concat_p1, concat_p_pp.
  refine (equiv_concat_r (concat_1p _) _ oE _).
  refine (equiv_whiskerR _ _ _ oE _).
  refine (equiv_moveR_Vp _ _ _ oE _).
  rewrite concat_p1.
  pose (isequiv_adjointify s r ep eta).
  refine (_ oE equiv_ap (ap s) _ _).
  apply equiv_concat_r.
  refine (cancelR _ _ (ep x) _).
  rewrite <- ap_compose.
  exact (concat_A1p ep (ep x)).
Qed.

(** The retraction of [retract_retractof_qidem] splits a quasi-idempotent,
    and its section takes a retract's quasi-idempotent. *)
Example retract_retractof_qidem_retr `{Univalence} {X : Type} (f : QuasiIdempotent X)
  : retract_retr retract_retractof_qidem f = split_idem_retract' f
  := idpath.

Example retract_retractof_qidem_sect `{Univalence} {X : Type} (R : RetractOf X)
  : retract_sect retract_retractof_qidem R = qidem_retract R
  := idpath.

(** The map of the coherent idempotent on the identity is the identity. *)
Example idem_idmap_map `{Univalence} (X : Type) (x : X) : idem_idmap X x = x
  := idpath.

(** The retract that the coherent idempotent on the identity
    corresponds to has, for its type, the sequential limit of the
    identity. *)
Example equiv_idempotent_retractof_idmap `{Univalence} (X : Type)
  : retract_type (equiv_idempotent_retractof X (idem_idmap X))
    = split_idem (idmap : X -> X)
  := idpath.
