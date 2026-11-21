(** The lex-modal fracture theorem. For modalities [O1] and [O2], with
    [O2] lex and the [O1]-connected types [O2]-modal ([Gluable]), the
    naturality square of [A -> O1 A] under [O2] is a pullback
    ([ispullback_fracture_square]); when also the [O2]-modal types are
    [O1]-connected ([Disjoint]), the universe is, under univalence, the
    Artin gluing of the [O1]- and [O2]-modal types along [O2]
    ([equiv_fracture_unglue]). The open and closed modalities of a
    proposition satisfy both hypotheses: FractureOpenClosed.

    Re-proved from Coq-HoTT (commit fd312335), module
    Modalities.Fracture (lines 1–155); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, over
    SyntheticHomotopy/LexModality.

    Contents:
    1. The fracture theorem
    2. The fracture gluing theorem

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Modalities.Fracture (lines 1–155);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 130 upstream lines;
    mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Limits.Pullback.
From HoTT Require Import Modalities.Modality.
From Quince.SyntheticHomotopy Require Import LexModality.

Local Open Scope path_scope.

Local Open Scope path_scope.

(** The fracture theorem for two modalities [O1] and [O2] and a type
    [A], when it holds, states that the naturality square

<<
 A   -->   O1 A
 |          |
 |          |
 V          V
O2 A --> O2 (O1 A)
>>

    is a pullback. This says in a certain precise sense that [A] can be
    recovered from its [O1]- and [O2]-reflections together with some
    information about how they fit together. If we think of [O1] and
    [O2] as subuniverses or subtoposes, then the fracture theorem says
    that their "union", or more precisely their *gluing*, is the whole
    universe.

    We will prove the fracture theorem holds under the assumptions that
    [O2] is lex, and that [O1]-connected types are [O2]-modal. Note that
    like lex-ness, the latter is also a "large" hypothesis. But also as
    with lex-ness, rather than hypothesize it polymorphically with a
    module type, we just hypothesize it in the obvious way and allow the
    polymorphism of the resulting theorem to be computed automatically.
    This actually gives more precise information: the fracture theorem
    for a particular type [A] only depends on this hypothesis for types
    [B] lying in the same universe as [A]. (In fact, as we will see, it
    only needs the special cases of the fibers of [to O1 A], but in
    examples it seems no harder to verify the general case.)

    It may sometimes happen that in addition, the "intersection" of [O1]
    and [O2] is trivial. This is naturally expressed in the context of
    the fracture theorem by saying that [O2]-modal types are
    [O1]-connected, i.e. the converse of the second hypothesis of our
    fracture theorem. When this also holds, we can show that the
    universe [Type] can actually be reconstructed, up to equivalence,
    from the universes of [O1]- and [O2]-modal types and the
    [O2]-reflection from the first to the second, using the "Artin
    gluing construction" from topos theory. *)

(** * 1. The fracture theorem *)

Section FractureTheorem.
  Context (O1 O2 : Modality).

  Definition fracture_square (A : Type)
  : O_functor O2 (to O1 A) o to O2 A == to O2 (O1 A) o to O1 A
  := to_O_natural O2 (to O1 A).

  Example fracture_square_apply (A : Type) (a : A)
    : fracture_square A a = to_O_natural O2 (to O1 A) a
    := idpath.

  (** Here are the hypotheses of the fracture theorem *)
  Context `{Lex O2}.

  Definition Gluable : Type
    := forall (A : Type), IsConnected O1 A -> In O2 A.
  Example Gluable_unfold
    : Gluable = forall (A : Type), IsConnected O1 A -> In O2 A
    := idpath.

  Context (ino2_isconnectedo1 : Gluable).

  (** The fracture theorem. *)
  Definition ispullback_fracture_square A
  : IsPullback (fracture_square A).
  Proof.
    apply ispullback_symm.
    nrefine (ispullback_connmap_mapino_commsq O2 _).
    1-3:exact _.
    2:rapply mapinO_between_inO.
    intros x; exact (ino2_isconnectedo1 _ _).
  Defined. (* data: an equivalence, whose inverse computes *)

  (** * 2. The fracture gluing theorem *)

  (** We now also assume the converse of the second hypothesis *)
  Definition Disjoint : Type
    := forall (A : Type), In O2 A -> IsConnected O1 A.

  Example Disjoint_unfold
    : Disjoint = forall (A : Type), In O2 A -> IsConnected O1 A
    := idpath.
  Context (isconnectedo1_ino2 : Disjoint).

  (** This implies that the universe decomposes into an [O1]-part, an
      [O2]-part, and a gluing map.  We define these pieces separately in
      order to make the maps transparent but the homotopies opaque. *)
  Definition fracture_glue_uncurried
  : { B : Type_ O1 & { C : Type_ O2 & C -> O2 B }} -> Type
    := fun BCf => Pullback BCf.2.2 (to O2 BCf.1).

  Definition fracture_glue
    (B C : Type) `{HB: In O1 B} `{HC: In O2 C} (f : C -> O2 B)
  : Type
    := fracture_glue_uncurried ((B;HB);((C;HC);f)).

  Definition fracture_unglue
  : Type -> { B : Type_ O1 & { C : Type_ O2 & C -> O2 B }}
  := fun A => ((O1 A ; O_inO A) ;
               ((O2 A ; O_inO A) ; O_functor O2 (to O1 A))).

  (** Gluing the pieces of [A] gives the pullback of the fracture
      square's cospan. *)
  Example fracture_glue_unglue (A : Type)
    : fracture_glue_uncurried (fracture_unglue A)
      = Pullback (O_functor O2 (to O1 A)) (to O2 (O1 A))
    := idpath.

  Example fracture_glue_pullback (B C : Type) `{In O1 B} `{In O2 C}
    (f : C -> O2 B)
    : fracture_glue B C f = Pullback f (to O2 B)
    := idpath.

  Definition fracture_unglue_isretr `{Univalence}
             (BCf : { B : Type_ O1 & { C : Type_ O2 & C -> O2 B }})
  : fracture_unglue (fracture_glue_uncurried BCf) = BCf.
  Proof.
    destruct BCf as [B [C f]].
    (** The first two components of our path will be applications of
        univalence.  We begin by observing that maps we will use are
        equivalences. *)
    assert (IsEquiv (O_rec ((to O2 B)^*' f))).
    { apply isequiv_O_rec_O_inverts.
      apply O_inverts_conn_map, conn_map_pullback'.
      intros ob; apply isconnectedo1_ino2.
      rapply mapinO_between_inO. }
    assert (IsEquiv (O_rec (f^* (to O2 B)))).
    { apply isequiv_O_rec_O_inverts.
      apply O_inverts_conn_map, conn_map_pullback; exact _. }
    (** Now we start building the path. *)
    simple refine (path_sigma' _ _ _).
    { apply path_TypeO; unfold ".1", ".2".
      exact (path_universe (O_rec ((to O2 B)^*' f))). }
    refine (transport_sigma' _ _ @ _); unfold ".1", ".2".
    simple refine (path_sigma' _ _ _).
    { apply path_TypeO; unfold ".1", ".2".
      exact (path_universe (O_rec (f^* (to O2 B)))). }
    (** It remains to identify the induced function with the given [f].
        We begin with some boilerplate. *)
    apply path_arrow; intros c.
    refine (transport_arrow_toconst _ _ _ @ _).
    refine (transport_arrow_fromconst
              (C := fun X:Type_ O1 => O2 X) _ _ _ @ _).
    refine (transport_compose O2 (TypeO_pr1 O1) _ _ @ _).
    refine (transport_compose idmap O2 _ _ @ _).
    (** Now we have to compute through the action of [ap] and [transport]
        on paths in sigmas and the universe.  In applying these it helps
        to specify a couple of intermediate steps explicitly. *)
    transitivity (transport idmap
                   (ap O2 (path_universe (O_rec ((to O2 B)^*' f))))
                   (O_functor O2 (to O1 (Pullback f (to O2 B)))
                              ((O_rec (f^* (to O2 B)))^-1 c)));
      [ apply ap11; repeat apply ap
      | transitivity (O_functor O2 (O_rec ((to O2 B)^*' f))
                        (O_functor O2 (to O1 (Pullback f (to O2 B)))
                                   ((O_rec (f^* (to O2 B)))^-1 c))) ].
    + exact (pr1_path_sigma_uncurried _ @ eisretr pr1 _).
    + refine (transport_compose idmap (TypeO_pr1 O2)
                (path_TypeO O2 (O2 (Pullback f (to O2 B)); _) C _)^
                c @ _).
      refine (ap (fun p => transport idmap p c) (ap_V _ _) @ _).
      refine (ap (fun p => transport idmap p^ c)
                 (pr1_path_sigma_uncurried _ @ eisretr pr1 _) @ _).
      exact (transport_path_universe_V _ _).
    + refine (ap (fun p => transport idmap p _)
                 (ap_O_path_universe O2 _) @ _).
      exact (transport_path_universe _ _).
    (** Now we're down to the real point. *)
    + refine ((O_functor_compose O2 _ _ _)^ @ _).
      refine (O_functor_homotopy O2 _ _ (O_rec_beta _) _ @ _).
      revert c; equiv_intro (O_rec (f^* (to O2 B))) x.
      refine (ap _ (eissect _ _) @ _).
      revert x; apply O_indpaths; intros x.
      refine (to_O_natural O2 _ x @ _).
      refine (_ @ ap f (O_rec_beta _ _)^).
      destruct x as [a [b q]]; exact (q^).
  Qed.

  Definition fracture_unglue_issect `{Univalence} (A : Type)
  : fracture_glue_uncurried (fracture_unglue A) = A.
  Proof.
    apply path_universe_uncurried, equiv_inverse.
    exact (Build_Equiv _ _ (pullback_corec (fracture_square A))
                      (ispullback_fracture_square A)).
  Qed.

  Definition isequiv_fracture_unglue `{Univalence}
  : IsEquiv fracture_unglue
    := isequiv_adjointify
         fracture_unglue
         fracture_glue_uncurried
         fracture_unglue_isretr
         fracture_unglue_issect.

  Definition equiv_fracture_unglue `{Univalence}
  : Type <~> { B : Type_ O1 & { C : Type_ O2 & C -> O2 B }}
    := Build_Equiv _ _ fracture_unglue isequiv_fracture_unglue.

  Example equiv_fracture_unglue_apply `{Univalence} (A : Type)
    : equiv_fracture_unglue A = fracture_unglue A
    := idpath.

End FractureTheorem.
