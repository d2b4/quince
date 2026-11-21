(** Varieties of function extensionality. The statements of function
    extensionality and of univalence as types, [Funext_type] and
    [Univalence_type]; naive, naive non-dependent and weak function
    extensionality; the implications among them, of which weak funext
    implying funext (through induction on homotopies) and naive
    non-dependent funext implying weak funext are the substantial ones,
    so the four are logically equivalent; and funext closed downward
    in the universes.

    Adapted from Coq-HoTT (commit fd312335), modules Metatheory.Core
    and Metatheory.FunextVarieties; the Coq-HoTT contributors, the
    proof originally Voevodsky's, simplified by P. Lumsdaine and
    M. Shulman. The modules are outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so they are re-proved here.

    Contents:
    1. Funext and univalence as types
    2. Naive and weak funext, and the easy implications
    3. Weak funext implies funext
    4. Naive non-dependent funext implies weak funext
    5. Downward closure

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Metatheory.Core,
    HoTT.Metatheory.FunextVarieties; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 10, 125 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.

Local Open Scope path_scope.

(** * 1. Funext and univalence as types *)

(** The kernel asserts these as axioms behind the classes [Funext] and
    [Univalence]; here they are types, so that one may prove one from
    another. *)
Definition Funext_type@{i j max} :=
  forall (A : Type@{i}) (P : A -> Type@{j}) f g,
    IsEquiv (@apD10@{i j max} A P f g).

(** Univalence is a property of one universe, stated one universe up. *)
Definition Univalence_type@{i iplusone} : Type@{iplusone} :=
  forall (A B : Type@{i}), IsEquiv (equiv_path@{i iplusone} A B).

(** * 2. Naive and weak funext, and the easy implications *)

(** Pointwise equal functions are equal. *)
Definition NaiveFunext :=
  forall (A : Type@{i}) (P : A -> Type@{j}) (f g : forall x, P x),
    (forall x, f x = g x) -> (f = g).

(** The same for non-dependent functions. *)
Definition NaiveNondepFunext :=
  forall (A B : Type) (f g : A -> B),
    (forall x, f x = g x) -> (f = g).

(** A product of contractible types is contractible. *)
Definition WeakFunext :=
  forall (A : Type) (P : A -> Type),
    (forall x, Contr (P x)) -> Contr (forall x, P x).

Definition Funext_implies_NaiveFunext@{i j max}
  : Funext_type@{i j max} -> NaiveFunext@{i j max}.
Proof.
  intros fe A P f g h.
  unfold Funext_type in *.
  exact ((@apD10 A P f g)^-1 h).
Defined. (* data: the path of functions, computed with *)

Definition NaiveFunext_implies_WeakFunext@{i j max}
  : NaiveFunext@{i j max} -> WeakFunext@{i j max}.
Proof.
  intros nf A P Pc.
  apply (Build_Contr _ (fun x => center (P x))).
  intros f; apply nf; intros x.
  apply contr.
Defined. (* data: a contraction, whose centre is computed with *)

Definition NaiveFunext_implies_NaiveNondepFunext@{i j max}
  : NaiveFunext@{i j max} -> NaiveNondepFunext@{i j max}
  := fun nf A B f g => nf A (fun _ => B) f g.

(** On the unit type, naive funext gives the path between two equal
    constant functions. *)
Example NaiveFunext_unit (nf : NaiveFunext)
  : (fun _ : Unit => tt) = (fun _ : Unit => tt)
  := nf Unit (fun _ => Unit) _ _ (fun _ => idpath).

(** * 3. Weak funext implies funext *)

(** Under weak funext the type of homotopies out of [f] has the
    universal property of the based path space. *)
Section Homotopies.
  Context (wf : WeakFunext).
  Context {A : Type} {B : A -> Type}.
  Context (f : forall x, B x).

  Let idhtpy : f == f := fun x => idpath (f x).

  (** The based homotopy space is contractible, a retract of
      [forall x, {y : B x & f x = y}]. Priority 1, so as not to
      override [Contr Unit]. *)
  #[export] Instance contr_basedhtpy : Contr {g : forall x, B x & f == g } | 1.
  Proof.
    unfold WeakFunext in wf.
    apply (Build_Contr _ (f; idhtpy)). intros [g h].
    pose (r := fun k => exist (fun g => f == g)
      (fun x => (k x).1) (fun x => (k x).2)).
    pose (s := fun (g : forall x, B x) (h : f == g) x => (g x ; h x)).
    (* The retraction holds judgmentally, by eta. *)
    change (r (fun x => (f x ; idpath (f x))) = r (s g h)).
    apply ap; srapply path_contr.
  Defined. (* computes: htpy_ind transports along its contraction *)

  Context (Q : forall g (h : f == g), Type).
  Context (d : Q f idhtpy).

  (** Homotopies have the elimination rule of the identity type. *)
  Definition htpy_ind g h : Q g h
    := @transport _ (fun gh => Q gh.1 gh.2) (f; idhtpy) (g; h)
         (@path_contr _ _ _ _) d.

  (** Its computation rule holds up to a path. *)
  Definition htpy_ind_beta : htpy_ind f idhtpy = d
    := transport (fun p : (f; idhtpy) = (f; idhtpy) =>
                    transport (fun gh => Q gh.1 gh.2) p d = d)
         (@path2_contr _ _ _ _
           (path_contr (f; idhtpy) (f; idhtpy)) (idpath _))^
         (idpath _).
End Homotopies.

(** Both sides use the same induction principle; the universes are
    kept. *)
Theorem WeakFunext_implies_Funext@{i j max}
  : WeakFunext@{i j max} -> Funext_type@{i j max}.
Proof.
  intros wf; hnf; intros A B f g.
  refine (isequiv_adjointify (@apD10 A B f g)
    (htpy_ind wf f (fun g' _ => f = g') idpath g) _ _).
  - revert g; refine (htpy_ind wf _ _ _).
    refine (ap _ (htpy_ind_beta wf _ _ _)).
  - intros h; destruct h.
    refine (htpy_ind_beta wf _ _ _).
Defined. (* data: an instance of IsEquiv, whose inverse is computed with *)

Definition NaiveFunext_implies_Funext : NaiveFunext -> Funext_type
  := WeakFunext_implies_Funext o NaiveFunext_implies_WeakFunext.

(** * 4. Naive non-dependent funext implies weak funext *)

(** Naive non-dependent funext makes postcomposition with an
    equivalence an equivalence. *)
Definition equiv_postcompose_from_NaiveNondepFunext
  (nf : NaiveNondepFunext) {A B C : Type} (f : B <~> C)
  : (A -> B) <~> (A -> C)
  := Build_Equiv
       _ _ (fun (g : A -> B) => f o g)
       (isequiv_adjointify
          (fun (g : A -> B) => f o g)
          (fun h => f^-1 o h)
          (fun h => nf _ _ _ _ (fun x => eisretr f (h x)))
          (fun g => nf _ _ _ _ (fun y => eissect f (g y)))).

(** With every [P x] contractible, [pr1 : {x : X & P x} -> X] is an
    equivalence, so the fibre of postcomposition with it over the
    identity, the type of sections of [pr1], is contractible; without
    funext [forall x, P x] is a retract of it, so contractible too. *)
Theorem NaiveNondepFunext_implies_WeakFunext
  : NaiveNondepFunext -> WeakFunext.
Proof.
  intros nf X P H.
  pose (T := (hfiber
    (equiv_postcompose_from_NaiveNondepFunext nf (equiv_pr1 P)) idmap)).
  exact (@contr_retract T _ _
           (fun fp x => transport P (ap10 fp.2 x) (fp.1 x).2)
           (fun f => ((fun x => (x ; f x)) ; 1)) (fun f => 1)).
Defined. (* data: a contraction, whose centre is computed with *)

(** The assumption's codomain universe is the maximum of the
    conclusion's two. *)
Definition NaiveNondepFunext_implies_Funext@{i j max}
  : NaiveNondepFunext@{i max max} -> Funext_type@{i j max}
  := WeakFunext_implies_Funext o NaiveNondepFunext_implies_WeakFunext.

(** * 5. Downward closure *)

(** Funext for a pair of universes gives it for smaller ones, by
    cumulativity. *)
Lemma Funext_downward_closed@{i j max i' j' max' | i <= max, j <= max,
    i' <= max', j' <= max', i' <= i, j' <= j}
  `{H : Funext_type@{i j max}} : Funext_type@{i' j' max'}.
Proof.
  hnf in *.
  exact (fun A P => H A P).
Defined. (* data: the larger universes' funext, computed with *)
