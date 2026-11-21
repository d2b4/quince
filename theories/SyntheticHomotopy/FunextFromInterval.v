(** Function extensionality from an interval. An interval type whose
    recursion computes judgmentally on the end points gives naive
    funext, so funext: a homotopy [p] is a map from the interval to the
    function type, and [ap] of it on the segment is a path of
    functions. The interval may be the suspension of the unit type, or
    [Trunc (-1) Bool], whose recursion into a proposition computes
    judgmentally, or, given funext, the impredicative [Trm Bool]; so
    funext holds exactly when such an interval exists.

    Adapted from Coq-HoTT (commit fd312335), modules
    Metatheory.IntervalImpliesFunext and Metatheory.TruncImpliesFunext;
    the Coq-HoTT contributors. The modules are outside the closed core
    of Coq-HoTT (docs/standards/kernel.md), so they are re-proved here;
    the interval of the first is SyntheticHomotopy/Interval's, whose
    end points' rules are judgmental.

    Contents:
    1. The interval implies funext
    2. Propositional truncation implies funext
    3. Funext implies an interval

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Metatheory.IntervalImpliesFunext,
    HoTT.Metatheory.TruncImpliesFunext; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 12, 53 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Truncations.Core Types.Bool.
From Quince.SyntheticHomotopy Require Import FunextVarieties Interval
  ImpredicativeTruncation.

Local Open Scope path_scope.

(** * 1. The interval implies funext *)

Definition funext_type_from_interval : Funext_type
  := WeakFunext_implies_Funext (NaiveFunext_implies_WeakFunext
    (fun A P f g p =>
      let h := fun (x : interval) (a : A) =>
        interval_rec _ (f a) (g a) (p a) x
        in ap h seg)).

(** The family of maps [h] above starts at [f], judgmentally. *)
Example interval_family_zero {A B : Type} (f g : A -> B) (p : f == g)
  : (fun a => interval_rec _ (f a) (g a) (p a) zero) = f
  := idpath.

(** * 2. Propositional truncation implies funext *)

(** [Trunc (-1) Bool] is an interval: its recursion factors through the
    contractible, so propositional, [{x : P & x = b}]. *)
Local Definition trunc_interval := Trunc (-1) Bool.

Local Definition trunc_interval_rec (P : Type) (a b : P) (p : a = b)
  : trunc_interval -> P.
Proof.
  refine ((pr1 : { x : P & x = b } -> P) o _).
  apply Trunc_rec.
  intros [].
  - exact (a; p).
  - exact (b; idpath).
Defined. (* computes: funext_type_from_trunc needs its end points' rules judgmentally *)

Local Example trunc_interval_rec_true (P : Type) (a b : P) (p : a = b)
  : trunc_interval_rec P a b p (tr true) = a
  := idpath.

Local Definition trunc_seg : tr true = tr false :> trunc_interval
  := path_ishprop _ _.

Definition funext_type_from_trunc : Funext_type
  := WeakFunext_implies_Funext (NaiveFunext_implies_WeakFunext
    (fun A P f g p =>
      let h := fun (x : trunc_interval) (a : A) =>
        trunc_interval_rec _ (f a) (g a) (p a) x
        in ap h trunc_seg)).

(** * 3. Funext implies an interval *)

(** Under funext (without resizing) [Trm Bool] is an interval with
    judgmental rules on its end points, so funext is equivalent to the
    existence of such an interval. *)
Section AssumeFunext.
  Context `{Funext}.

  Definition finterval := Trm Bool.

  Definition finterval_rec (P : Type) (a b : P) (p : a = b)
    : finterval -> P.
  Proof.
    refine ((pr1 : { x : P & x = b } -> P) o _).
    apply Trm_rec.
    intros [].
    - exact (a; p).
    - exact (b; idpath).
  Defined. (* computes: finterval_rec_beta reduces through it *)

  Definition finterval_rec_beta (P : Type) (a b : P) (p : a = b)
    : finterval_rec P a b p (trm true) = a
    := idpath.

  Definition fseg : trm true = trm false :> finterval
    := path_ishprop _ _.

  Definition funext_type_from_finterval : Funext_type
    := WeakFunext_implies_Funext (NaiveFunext_implies_WeakFunext
      (fun A P f g p =>
        let h := fun (x : finterval) (a : A) =>
          finterval_rec _ (f a) (g a) (p a) x
          in ap h fseg)).
End AssumeFunext.
