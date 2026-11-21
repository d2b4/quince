(** π-systems and λ-systems. A family of subsets of [X], a predicate
    [L : (X -> HProp) -> Type] as the measurable subsets are, is a
    π-system when it is closed under binary intersections, and a
    λ-system (a Dynkin system) when its membership is a proposition, it
    holds the whole space, a subset with exactly the members outside one
    of its subsets is in it, and the union of a disjoint sequence of its
    subsets is in it. A σ-algebra is a λ-system; under [ExcludedMiddle] a
    λ-system that is a π-system is a σ-algebra: it is closed under
    binary unions, through complements, so the unions [U₀ ⊔ ... ⊔ Uₙ]
    are in it, and so are their successive differences, which are
    disjoint and have the same union as the sequence.

    Re-proved from FormalML ProbTheory/Dynkin ([Pi_system],
    [Lambda_system], [Pi_Lambda_sa]; the module names no author; IBM's
    FormalML project); Durrett, *Probability: Theory and Examples*,
    5th edition (version of January 11, 2019), section 2.1 and appendix
    A (pp. 456–457, Theorem A.1.4 and its proof), for the statements.
    Durrett's λ-systems are closed under proper differences and
    increasing unions; these, as FormalML's, under complements and
    disjoint unions, an equivalent definition.
    Changes: the families as predicates in [Type] rather than [Prop],
    membership a proposition as a law; the complement law asks for any
    subset with the complement's members, as [IsSigmaAlgebra]'s does,
    in place of a law that membership respects equivalence of subsets;
    the disjoint sequence by [DisjointDifferences]'s differences of the
    finite unions.

    Contents:
    1. π-systems and λ-systems
    2. Closure properties of λ-systems
    3. A λ-system and π-system is a σ-algebra

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/Dynkin (`Pi_system`,
    `Lambda_system`, `lambda_complement_alt`, `Pi_Lambda_sa`, lines 1-353
    read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 697 upstream
    lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice CompleteLattice Subsets.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure DisjointDifferences.

Local Open Scope hierarchy_scope.

(** * 1. π-systems and λ-systems *)

Class IsPiSystem {X : Type} (L : (X -> HProp) -> Type)
  := pi_meet : forall U V : X -> HProp, L U -> L V -> L (U ⊓ V).

Class IsLambdaSystem {X : Type} (L : (X -> HProp) -> Type) := {
  lambda_hprop :: forall U : X -> HProp, IsHProp (L U) ;
  lambda_top : L ⊤ ;
  lambda_complement_of : forall U V : X -> HProp,
    L U -> (forall x, V x <-> ~ U x) -> L V ;
  lambda_disjoint_sup : forall U : nat -> X -> HProp,
    (forall n, L (U n)) -> Disjoint U -> L (sup U) }.

(** Every family of the discrete σ-algebra's: all subsets. *)
Global Instance ispisystem_all {X : Type} : IsPiSystem (fun _ : X -> HProp => Unit)
  := fun _ _ _ _ => tt.

Example pi_meet_all {X : Type} (U V : X -> HProp)
  : pi_meet (L := fun _ : X -> HProp => Unit) U V tt tt = tt := idpath.

Global Instance islambdasystem_all {X : Type} : IsLambdaSystem (fun _ : X -> HProp => Unit)
  := Build_IsLambdaSystem X _ (fun _ => _) tt (fun _ _ _ _ => tt) (fun _ _ _ => tt).

(** A σ-algebra is a λ-system and a π-system. *)
Global Instance islambdasystem_sigma {X : Type} `{IsSigmaAlgebra X}
  : IsLambdaSystem (@is_measurable X _).
Proof.
  snapply Build_IsLambdaSystem.
  - exact _.
  - exact measurable_top.
  - exact measurable_complement_of.
  - intros U mU _. exact (measurable_sup U mU).
Qed.

Global Instance ispisystem_sigma `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{IsSigmaAlgebra X}
  : IsPiSystem (@is_measurable X _)
  := measurable_meet.

(** * 2. Closure properties of λ-systems

    A λ-system holds the empty subset and the complements of its
    members, and the union of two disjoint members. Under
    [ExcludedMiddle], for a member [A] the subsets [V] with [A ⊓ V] a
    member form a λ-system: [A ⊓ V'], for [V'] the complement of [V], is
    the complement of the disjoint union of the complement of [A] and
    [A ⊓ V]. *)

Section Lambda.

  Context {X : Type} (L : (X -> HProp) -> Type) `{!IsLambdaSystem L}.

  Lemma lambda_ext `{ua : Univalence}
      (U V : X -> HProp) (lU : L U) (p : subset U V) (q : subset V U) : L V.
  Proof. exact (transport L (path_subset U V p q) lU). Qed.

  Lemma lambda_bot : L ⊥.
  Proof.
    refine (lambda_complement_of ⊤ ⊥ lambda_top _). intros x.
    split; [intros [] | intros n; exact (n tt)].
  Qed.

  Lemma lambda_compl `{ua : Univalence} (U : X -> HProp) (lU : L U) : L (complement U).
  Proof. exact (lambda_complement_of U _ lU (fun x => (idmap, idmap))). Qed.

  Lemma lambda_join_disjoint `{ua : Univalence} (U V : X -> HProp) (lU : L U) (lV : L V)
    (d : forall x, U x -> V x -> Empty)
    : L (U ⊔ V).
  Proof.
    rewrite <- path_sup_seq_two. refine (lambda_disjoint_sup _ _ (disjoint_seq_two U V d)).
    intros [|[|n]]; [exact lU | exact lV | exact lambda_bot].
  Qed.


  Definition islambdasystem_meet_l `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (lA : L A)
    : IsLambdaSystem (fun V => L (A ⊓ V)).
  Proof.
    snapply Build_IsLambdaSystem.
    - intros V. exact (@lambda_hprop X L _ (A ⊓ V)).
    - exact (lambda_ext A _ lA (fun x a => (a, tt)) (fun x => fst)).
    - intros U W lU cW.
      pose proof (lambda_join_disjoint _ _ (lambda_compl A lA) lU
                    (fun x na au => na (fst au))) as lJ.
      refine (lambda_complement_of _ _ lJ _). intros x. split.
      + intros [a w] j. strip_truncations. destruct j as [na | [_ u]];
          [exact (na a) | exact (fst (cW x) w u)].
      + intros n. destruct (LEM (A x) _) as [a | na]; [| destruct (n (tr (inl na)))].
        exact (a, snd (cW x) (fun u => n (tr (inr (a, u))))).
    - intros U lU dU.
      refine (lambda_ext _ _ (@lambda_disjoint_sup X L _ (fun n => A ⊓ U n) lU
                                (fun m n x (um : A x * U m x) (un : A x * U n x)
                                 => dU m n x (snd um) (snd un))) _ _).
      + intros x w. strip_truncations. destruct w as [n [a u]]. exact (a, tr (n; u)).
      + intros x [a w]. strip_truncations. destruct w as [n u]. exact (tr (n; (a, u))).
  Defined. (* data: its value is computed with *)

End Lambda.

(** * 3. A λ-system and π-system is a σ-algebra *)

Section PiLambda.

  Context {X : Type} (L : (X -> HProp) -> Type)
    `{!IsPiSystem L} `{!IsLambdaSystem L}.

  (** The union of two members is the complement of the intersection of
      their complements. *)
  Lemma pi_lambda_join `{lem : ExcludedMiddle} `{ua : Univalence}
      (U V : X -> HProp) (lU : L U) (lV : L V) : L (U ⊔ V).
  Proof.
    refine (lambda_complement_of _ _
              (pi_meet _ _ (lambda_compl L U lU) (lambda_compl L V lV)) _).
    intros x. split.
    - intros w [nu nv]. strip_truncations. destruct w as [u | v]; [exact (nu u) | exact (nv v)].
    - intros n. destruct (LEM (U x) _) as [u | nu]; [exact (tr (inl u)) |].
      destruct (LEM (V x) _) as [v | nv]; [exact (tr (inr v)) | destruct (n (nu, nv))].
  Qed.

  Lemma pi_lambda_union_upto `{lem : ExcludedMiddle} `{ua : Univalence}
      (U : nat -> X -> HProp) (lU : forall n, L (U n)) (n : nat)
    : L (union_upto U n).
  Proof.
    induction n as [| n IH]; [exact (lU 0%nat) | exact (pi_lambda_join _ _ IH (lU _))].
  Qed.

  Lemma pi_lambda_sup `{lem : ExcludedMiddle} `{ua : Univalence}
      (U : nat -> X -> HProp) (lU : forall n, L (U n)) : L (sup U).
  Proof.
    pose (W := union_upto U).
    assert (inc : forall n, subset (W n) (W (S n))) by (intros n x w; exact (tr (inl w))).
    assert (e : sup (seq_diff W) = sup U).
    { refine (_ @ path_sup_union_upto U). apply path_subset.
      - intros x w. strip_truncations. destruct w as [k d].
        exact (tr (k; subset_seq_diff W k x d)).
      - intros x w. strip_truncations. destruct w as [k u]. exact (seq_diff_cover W k x u). }
    rewrite <- e. refine (lambda_disjoint_sup _ _ (disjoint_seq_diff W inc)).
    intros [| k]; [exact (pi_lambda_union_upto U lU 0%nat) |].
    exact (pi_meet _ _ (pi_lambda_union_upto U lU (S k))
             (lambda_compl L _ (pi_lambda_union_upto U lU k))).
  Qed.

  (** A λ-system that is a π-system is a σ-algebra. *)
  Definition issigmaalgebra_pi_lambda `{lem : ExcludedMiddle} `{ua : Univalence}
      : @IsSigmaAlgebra X L
    := Build_IsSigmaAlgebra X L lambda_hprop (lambda_bot L) lambda_complement_of pi_lambda_sup.

End PiLambda.

Example issigmaalgebra_pi_lambda_bot `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type}
  (L : (X -> HProp) -> Type) `{!IsPiSystem L} `{!IsLambdaSystem L}
  : @measurable_bot X L (issigmaalgebra_pi_lambda L) = lambda_bot L := idpath.

Example islambdasystem_meet_l_top `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type}
  (L : (X -> HProp) -> Type) `{!IsLambdaSystem L} (A : X -> HProp) (lA : L A)
  : @lambda_top X _ (islambdasystem_meet_l L A lA)
    = lambda_ext L A _ lA (fun x a => (a, tt)) (fun x => fst) := idpath.
