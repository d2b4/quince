(** Path spaces of sequential colimits. The paths between two points
    [inj A n a1] and [inj A n a2] of a sequential colimit are the colimit
    of the paths between the shifts of [a1] and [a2]
    ([equiv_path_colim_zero], [equiv_path_colim]); hence a sequence of
    [k]-truncated types has a [k]-truncated colimit
    ([trunc_seq_colim]). Theorem 7.4 (page 11) and Corollary 7.7, item 1
    (page 12), of Sojakova, van Doorn and Rijke, "Sequential Colimits in
    Homotopy Type Theory", LICS '20 (the authors' PDF).

    Adapted from Coq-HoTT (commit fd312335), module Colimits.Sequential
    (lines 579–631); the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here.

    Contents:
    1. Path spaces
    2. Truncation

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy Diagram, DiagramEquiv, DiagramShapes,
    Colimit, ColimitFunctor, SequentialColimit, SequentialShift, FibSequence,
    SequentialSigma; Categories Chain; Combinatorics Graph; HoTT Basics,
    Types, Homotopy.IdentitySystems.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Homotopy.IdentitySystems.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Chain.
From Quince.SyntheticHomotopy Require Import Diagram DiagramEquiv DiagramShapes
  Colimit ColimitFunctor SequentialColimit SequentialShift FibSequence
  SequentialSigma.

Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** * 1. Path spaces *)

(** The sequence of paths between the shifts of two points of [A 0];
    Theorem 7.4. *)
Definition path_seq (A : Sequence) (a1 a2 : A 0)
  := Build_Sequence (fun k => a1^+k = a2^+k) (fun k p => ap (fun a => a^+) p).

Example path_seq_obj (A : Sequence) (a1 a2 : A 0) (k : nat)
  : path_seq A a1 a2 k = (a1^+k = a2^+k)
  := idpath.

(** Paths in the colimit between points of [A 0]; Theorem 7.4, first
    part. *)
Definition equiv_path_colim_zero `{Univalence} {A : Sequence} (a1 a2 : A 0) :
  (inj A 0 a1 = inj A 0 a2) <~> Colimit (path_seq A a1 a2).
Proof.
  pose (B := Build_FibSequence A (fun x => a1^+(x.1) = x.2)
                               (fun x => ap (fun a => a^+))).
  transitivity (fib_seq_to_type_fam B (inj A 0 a2)).
  + symmetry; srapply equiv_path_from_contr.
    - exact (inj (fib_seq_to_seq B (0; a1)) 0 idpath).
    - srefine (contr_equiv _ (seq_colim_sum_to_sum_seq_colim B)).
      srapply contr_colim_contr_seq; intro k; srapply contr_basedpaths.
  + srapply equiv_functor_colimit;
      srefine (transitivity (equiv_fib_seq_to_seq B (0; a2)) _).
    srapply Build_diagram_equiv.
    * srapply Build_DiagramMap.
      - exact (fun n => coe (ap B (seq_shift_pair_from_zero a2 n))).
      - intros n m p b; destruct p.
        srapply (coe_ap_natural _ _ (seq_shift_pair_from_zero a2 n)).
    * exact _.
Defined. (* data: an equivalence; its maps are computed with *)

Example equiv_path_colim_zero_idpath `{Univalence} {A : Sequence} (a : A 0)
  : equiv_path_colim_zero a a idpath = inj (path_seq A a a) 0 idpath
  := idpath.

(** Paths in the colimit between points of [A n]; Theorem 7.4, second
    part. *)
Definition equiv_path_colim `{Univalence} {A : Sequence} n (a1 a2 : A n) :
  (inj A n a1 = inj A n a2) <~> Colimit (path_seq (shift_seq A n) a1 a2).
Proof.
  srefine (transitivity _ (equiv_path_colim_zero _ _)); symmetry.
  srapply (@equiv_ap _ _ (colim_shift_seq_to_colim_seq A n)).
Defined. (* data: an equivalence, composed of two *)

(** * 2. Truncation *)

Local Open Scope trunc_scope.

(** A sequence of [k]-truncated types has a [k]-truncated colimit;
    Corollary 7.7, item 1, for [k >= -1]. *)
#[export] Instance trunc_seq_colim `{Univalence} {A : Sequence} k :
  (forall n, IsTrunc k (A n)) -> IsTrunc k (Colimit A) | 100.
Proof.
  revert A; induction k as [ | k IHk].
  - exact contr_colim_contr_seq.
  - intros A trH; apply istrunc_S; srapply Colimit_ind.
    + intro n; revert trH; revert A; induction n as [ | n IHn].
      * intros A trH a; srapply Colimit_ind.
        { intros m b; revert b; revert a; revert trH; revert A;
            induction m as [ | m IHm].
          { intros A trH a b.
            exact (istrunc_equiv_istrunc _ (equiv_inverse (equiv_path_colim _ a b))). }
          { intros A trH a b.
            srefine (istrunc_equiv_istrunc _
                       (equiv_inverse (equiv_concat_l (glue A _ a) _))).
            srapply (@istrunc_equiv_istrunc _ _ _ k
                       (IHm (succ_seq A) _ (@arr _ A 0%nat _ idpath a) b)).
            srapply (equiv_ap (colim_succ_seq_to_colim_seq A)). }}
        { intros n m p b; snapply path_ishprop; snapply ishprop_istrunc; exact _. }
      * intros A trH a; srapply (functor_forall_equiv_pb (colim_succ_seq_to_colim_seq A)).
        intro x; srapply (@istrunc_equiv_istrunc _ _ _ k (IHn (succ_seq A) _ a x)).
        srapply equiv_ap.
    + intros n m p a; snapply path_ishprop; snapply istrunc_forall.
      intro x; srapply ishprop_istrunc.
Qed.

(** The colimit of a sequence of sets is a set. *)
Example ishset_seq_colim `{Univalence} (A : Sequence)
  (h : forall n, IsHSet (A n))
  : IsHSet (Colimit A)
  := trunc_seq_colim 0 h.
