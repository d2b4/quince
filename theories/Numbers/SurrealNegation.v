(** Negation of surreal numbers: [negate] swaps the left and right
    options of a cut, recursively, for any option sort closed under
    swapping its two sides; [negate_cut] is its computation on a cut,
    and [negate one = minusone].

    Re-proved from Coq-HoTT Spaces.No.Negation onto the Quince tower,
    with upstream's definitions and proofs, over the kernel's seed
    Spaces.No.Core (the surreals of the HoTT book, section 11.6).
    Differences: upstream's [Goal negate one = minusone] is the
    computing example [negate_one].

    Contents:
    1. Option sorts with negation
    2. Negation and its computation on cuts

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Spaces.No.Negation; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 58 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Spaces.No.Core.

Local Open Scope path_scope.
Local Open Scope surreal_scope.

(** * 1. Option sorts with negation *)

(** Negation requires the option sorts to be symmetric. *)
Class HasNegation (S : OptionSort)
  := symmetric_options :: forall L R, InSort S L R -> InSort S R L.

Instance hasnegation_maxsort : HasNegation MaxSort
  := fun _ _ _ => tt.

Instance hasnegation_decsort : HasNegation DecSort.
Proof.
  intros L R [? ?]; split; assumption.
Qed.

(** * 2. Negation and its computation on cuts *)

Section HasNegation.
  Universe i.
  Context {S : OptionSort@{i}} `{HasNegation S}.
  Let No := GenNo S.

  Definition negate : No -> No.
  Proof.
    simple refine (No_rec No (fun x y => y <= x) (fun x y => y < x)
                          _ _ _ _ _); intros.
    - exact {{ fxR | fxL // fun r l => fxcut l r }}.
    - apply path_No; assumption.
    - cbn in *. apply le_lr; intros; [ apply dq | apply dp ].
    - cbn in *. apply lt_r with l; intros; assumption.
    - cbn in *. apply lt_l with r; intros; assumption.
  Defined. (* data: the negation map *)

  (** More useful is the following rewriting lemma. *)
  Definition negate_cut
             {L R : Type@{i} } {Sx : InSort S L R}
             (xL : L -> No) (xR : R -> No)
             (xcut : forall (l : L) (r : R), xL l < xR r)
    : { nxcut : forall r l, negate (xR r) < negate (xL l) &
        negate {{ xL | xR // xcut }} =
        {{ (fun r => negate (xR r)) | (fun l => negate (xL l)) // nxcut }} }.
  Proof.
    eexists.
    unfold negate at 1; rewrite No_rec_cut.
    reflexivity.
  Defined. (* data: the cut witness, which [negate_one] rewrites along *)

  (** [No_rec] applied to a cut reduces definitionally to a cut with
      the expected options, so [negate one] is a cut and [le_lr]
      compares it with [minusone]. *)
  Context `{InSort S Empty Empty} `{InSort S Unit Empty}.
  Example negate_one : negate one = minusone.
  Proof.
    unfold one; rewrite (negate_cut _ _ _).2.
    apply path_No; apply le_lr; intros.
    - elim l.
    - apply lt_r with r.
      unfold zero; rewrite (negate_cut _ _ _).2.
      apply le_lr; apply Empty_ind.
    - elim l.
    - unfold zero; rewrite (negate_cut _ _ _).2.
      apply lt_r with r.
      apply le_lr; apply Empty_ind.
  Qed.

End HasNegation.
