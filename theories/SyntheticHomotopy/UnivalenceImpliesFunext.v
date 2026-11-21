(** Univalence implies function extensionality. Under univalence,
    postcomposition with an equivalence is an equivalence; applied to
    the projections out of the free path space it gives naive
    non-dependent funext, and from it weak funext and funext, for
    functions whose domain lies in the univalent universe. This
    justifies the kernel's axiom that univalence gives funext.

    Adapted from Coq-HoTT (commit fd312335), module
    Metatheory.UnivalenceImpliesFunext; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here. Univalence is
    an explicit argument where upstream's is an instance, and
    [univalence_isequiv_postcompose] takes the map explicitly.

    Contents:
    1. Postcomposition with an equivalence
    2. Univalence implies funext

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Metatheory.UnivalenceImpliesFunext;
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 85 upstream lines;
    adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.SyntheticHomotopy Require Import FunextVarieties.

Local Open Scope path_scope.

Section UnivalenceImpliesFunext.
  Context (ua : Univalence_type).

  (** * 1. Postcomposition with an equivalence *)

  (** Every equivalence is [equiv_path] of a path, and for the
      identity path postcomposition is the identity. *)
  Theorem univalence_isequiv_postcompose {A B : Type} (w : A -> B)
    `{H0 : IsEquiv A B w} (C : Type)
    : IsEquiv (fun (g : C -> A) => w o g).
  Proof.
    unfold Univalence_type in *.
    refine (isequiv_adjointify
              (fun (g : C -> A) => w o g)
              (fun (g : C -> B) => w^-1 o g)
              _
              _);
    intro;
    pose (Build_Equiv _ _ w _) as w';
    change H0 with (@equiv_isequiv _ _ w');
    change w with (@equiv_fun _ _ w');
    clearbody w'; clear H0 w;
    rewrite <- (@eisretr _ _ (@equiv_path A B) (ua A B) w');
    generalize ((@equiv_inv _ _ (equiv_path A B) (ua A B)) w');
    intro p;
    clear w';
    destruct p;
    reflexivity.
  Defined. (* data: an instance of IsEquiv, whose inverse is computed with *)

  (** * 2. Univalence implies funext *)

  (** Postcomposition with the source and with the target projection
      of the free path space [{xy : B * B & fst xy = snd xy}] are
      equivalences. *)
  Local Instance isequiv_src_compose (A B : Type)
    : @IsEquiv (A -> {xy : B * B & fst xy = snd xy})
               (A -> B)
               (fun g => (fst o pr1) o g).
  Proof.
    rapply univalence_isequiv_postcompose.
    refine (isequiv_adjointify
              (fst o pr1) (fun x => ((x, x); idpath))
              (fun _ => idpath)
              _);
      let p := fresh in
      intros [[? ?] p];
        simpl in p; destruct p;
        reflexivity.
  Defined. (* data: an instance of IsEquiv, whose inverse is computed with *)

  Local Instance isequiv_tgt_compose (A B : Type)
    : @IsEquiv (A -> {xy : B * B & fst xy = snd xy})
               (A -> B)
               (fun g => (snd o pr1) o g).
  Proof.
    rapply univalence_isequiv_postcompose.
    refine (isequiv_adjointify
              (snd o pr1) (fun x => ((x, x); idpath))
              (fun _ => idpath)
              _);
      let p := fresh in
      intros [[? ?] p];
        simpl in p; destruct p;
        reflexivity.
  Defined. (* data: an instance of IsEquiv, whose inverse is computed with *)

  (** [f] and [g] are the target projections of [d] and [e] below,
      whose source projections agree; postcomposition with the source
      projection being an equivalence, [d = e]. *)
  Theorem Univalence_implies_FunextNondep : NaiveNondepFunext.
  Proof.
    intros A B f g p.
    pose (d := fun x : A =>
      exist (fun xy => fst xy = snd xy) (f x, f x) (idpath (f x))).
    pose (e := fun x : A =>
      exist (fun xy => fst xy = snd xy) (f x, g x) (p x)).
    change f with ((snd o pr1) o d).
    change g with ((snd o pr1) o e).
    rapply (ap (fun g => snd o pr1 o g)).
    pose (fun A B x y => @equiv_inv _ _ _
      (@isequiv_ap _ _ _ (@isequiv_src_compose A B) x y)) as H'.
    apply H'.
    reflexivity.
  Defined. (* data: the path of functions, computed with *)
End UnivalenceImpliesFunext.

Definition Univalence_implies_WeakFunext : Univalence_type -> WeakFunext
  := NaiveNondepFunext_implies_WeakFunext o Univalence_implies_FunextNondep.

(** Only the codomain universe need be univalent, the domain no larger
    than it. *)
Definition Univalence_type_implies_Funext_type
  (ua : Univalence_type@{j jplusone})
  : Funext_type@{i j j}
  := NaiveNondepFunext_implies_Funext
       (Univalence_implies_FunextNondep ua).

(** Under univalence, postcomposing with the identity equivalence is
    the identity on the underlying functions. *)
Example univalence_postcompose_idmap (ua : Univalence_type) (C : Type)
  : @equiv_fun _ _ (Build_Equiv _ _ _
      (univalence_isequiv_postcompose ua (idmap : Unit -> Unit) C))
    = (fun g => g)
  := idpath.
