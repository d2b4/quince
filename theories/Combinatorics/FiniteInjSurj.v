(** Injections, surjections and enumerations of finite types. An
    embedding between finite types gives an inequality of their
    cardinalities, by induction on the domain's cardinality with a
    transposition moving the image of the last element to the last
    place; a surjection gives the reverse inequality, since [Fin m] is
    projective, so the surjection has a section, which is injective. A
    map from [nat] to a finite type repeats a value.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Finite.Finite, lines 630–755; the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); the proofs are upstream's, over the
    kernel's Basics, Types, Universes.HSet, Truncations, Modalities,
    HFiber and Spaces.Nat.Core and Quince's Hierarchy/Fin, FinTranspose,
    FinSegments and Combinatorics/FiniteType, FiniteDecidable,
    FiniteSubset.

    Contents:
    1. Injections
    2. Surjections
    3. Enumerations
    4. Examples

    Layer: Combinatorics.
    Dependencies: HoTT Basics, Types, Universes.HSet, Truncations.Core,
    Modalities.ReflectiveSubuniverse, Modalities.Modality, HFiber,
    Spaces.Nat.Core; Hierarchy Fin, FinTranspose, FinSegments;
    Combinatorics FiniteType, FiniteDecidable, FiniteSubset.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.HSet Truncations.Core HFiber
  Modalities.ReflectiveSubuniverse Modalities.Modality Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin FinTranspose FinSegments.
From Quince.Combinatorics Require Import FiniteType FiniteDecidable
  FiniteSubset.

Local Open Scope path_scope.
Local Open Scope nat_scope.

(** * 1. Injections *)

Definition leq_inj_finite {X Y} {fX : Finite X} {fY : Finite Y}
           (f : X -> Y) (i : IsEmbedding f)
: fcard X <= fcard Y.
Proof.
  assert (MapIn (Tr (-1)) f) by exact _. clear i.
  destruct fX as [n e]; simpl.
  destruct fY as [m e']; simpl.
  strip_truncations.
  pose (g := e' o f o e^-1).
  assert (MapIn (Tr (-1)) g) by (unfold g; exact _).
  clearbody g. clear e e'. generalize dependent m.
  induction n as [|n IHn].
  1: exact _.
  intros m g ?.
  assert (i : IsInjective g) by (apply isinj_embedding; exact _).
  destruct m as [|m].
  { elim (g (inr tt)). }
  pose (h := (fin_transpose_last_with m (g (inr tt)))^-1 o g).
  assert (MapIn (Tr (-1)) h) by (unfold h; exact _).
  assert (Ha : forall a:Fin n, is_inl (h (inl a))).
  { intros a.
    remember (g (inl a)) as b eqn:p.
    destruct b as [b|[]].
    - assert (q : g (inl a) <> (g (inr tt))).
      { intros r. exact (inl_ne_inr _ _ (i _ _ r)). }
      rewrite p in q; apply symmetric_neq in q.
      assert (r : h (inl a) = inl b).
      { unfold h; apply moveR_equiv_V; symmetry.
        exact (fin_transpose_last_with_rest m (g (inr tt)) b q @ p^). }
      rewrite r; exact tt.
    - assert (q : h (inl a) = g (inr tt)).
      { unfold h; apply moveR_equiv_V; symmetry.
        refine (_ @ p^); apply fin_transpose_last_with_with. }
      rewrite q.
      destruct (is_inl_or_is_inr (g (inr tt))) as [l|r]; try assumption.
      assert (s := inr_un_inr _ r).
      revert s; generalize (un_inr (g (inr tt)) r); intros [] s.
      elim (inl_ne_inr _ _ (i _ _ (p @ s))). }
  assert (Hb : forall b:Unit, is_inr (h (inr b))).
  { intros [].
    assert (q : h (inr tt) = inr tt).
    { unfold h; apply moveR_equiv_V; symmetry.
      apply fin_transpose_last_with_last. }
    rewrite q; exact tt. }
  apply leq_succ.
  exact (IHn m (unfunctor_sum_l h Ha)
             (mapinO_unfunctor_sum_l (Tr (-1)) h Ha Hb)).
Qed.

(** * 2. Surjections *)

Definition geq_surj_finite {X Y} {fX : Finite X} {fY : Finite Y}
           (f : X -> Y) (i : IsSurjection f)
  : fcard X >= fcard Y.
Proof.
  destruct fX as [n e], fY as [m e']; simpl.
  assert (k := isprojective_fin_n m).
  strip_truncations.
  pose (g := e' o f o e^-1).
  assert (k' : IsSurjection g) by exact _ .
  clearbody g; clear i f.
  assert (j := k (Fin n) _ (Fin m) _ idmap g k').
  strip_truncations.
  simpl; destruct j as [s is_section].
  change n with (fcard (Fin n)).
  change m with (fcard (Fin m)).
  apply (leq_inj_finite s).
  apply isembedding_isinj_hset, (isinj_section is_section).
Qed.


(** * 3. Enumerations *)

(** A sequence in a finite type repeats itself. *)
Section Enumeration.
  Context `{Funext} {X} `{Finite@{_ Set _} X} (e : nat -> X).

  Let er (n : nat) : Fin n -> X
    := fun k => e (nat_fin n k).

  Lemma finite_enumeration_stage (n : nat)
  : IsEmbedding (er n)
    + { n : nat & { k : nat & e n = e (n + k).+1 }}.
  Proof.
    induction n as [|n [IH|IH]].
    - left. intros x.
      apply hprop_inhabited_contr; intros [[] _].
    - destruct (detachable_image_finite (er n) (er n.+1 (inr tt)))
        as [[k p]|ne].
      + right.
        exists (nat_fin n k).
        exists (nat_fin_compl n k).
        rewrite nat_fin_compl_compl.
        exact p.
      + left. intros x.
        apply hprop_allpath.
        intros k l.
        apply path_sigma_hprop.
        destruct k as [[k|[]] p], l as [[l|[]] q]; simpl.
        * apply isinj_embedding in IH.
          apply ap.
          apply IH.
          unfold er in p, q. simpl in p, q.
          exact (p @ q^).
        * refine (Empty_rec (ne _)).
          exists k.
          exact (p @ q^).
        * refine (Empty_rec (ne _)).
          exists l.
          exact (q @ p^).
        * reflexivity.
    - right; exact IH.
  Defined. (* data: the stage, which finite_enumeration_repeats computes *)

  Definition finite_enumeration_repeats
  : { n : nat & { k : nat & e n = e (n + k).+1 }}.
  Proof.
    destruct (finite_enumeration_stage (fcard X).+1) as [p|?].
    - assert (q := leq_inj_finite (er (fcard X).+1) p); simpl in q.
      elim (lt_irrefl _ q).
    - assumption.
  Defined. (* data: the repeated place, which an Example computes *)

End Enumeration.

(** * 4. Examples *)

(** A constant sequence repeats at once. *)
Example finite_enumeration_repeats_example `{Funext}
  : pr1 (finite_enumeration_repeats (X := Fin 1) (fun _ => fin_zero)) = 0.
Proof. reflexivity. Qed.

Example geq_surj_finite_example : fcard (Fin 2) >= fcard (Fin 2).
Proof. exact (geq_surj_finite idmap _). Qed.
