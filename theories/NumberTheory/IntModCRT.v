(** The Chinese remainder theorem as a ring isomorphism: for coprime
    positive naturals [m] and [n], [zmod (m n)] is equivalent to
    [zmod m × zmod n] by a ring homomorphism. The map is induced by the
    two projections; its inverse sends a pair of classes to the class of
    the Bézout combination of their least residues. Both round trips are
    checked on representatives, so, unlike section 9's general theorem,
    no Univalence is needed, and the inverse computes.

    Original, section 9's ChineseRemainder specialised, with Mathlib
    [ZMod.chineseRemainder] as the statement list only.

    Contents:
    1. The map
    2. The inverse
    3. The ring equivalence

    Layer: NumberTheory.
    Dependencies: IntBezout, IntResidue, IntMod, IntModFinite, IntCRT;
    Algebra QuotientGroup, RingHom, IdealGenerated, QuotientRing,
    ProductRing, ChineseRemainder, Divisibility, CRingTactic; Numbers
    Int; Hierarchy Operations, Notations, Monoid, Ring; HoTT Basics,
    Types, Colimits.Quotient, Spaces.Nat, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import QuotientGroup RingHom IdealGenerated QuotientRing ProductRing
  ChineseRemainder Divisibility CRingTactic.
From Quince.NumberTheory Require Import IntBezout IntResidue IntMod IntModFinite IntCRT.

Local Open Scope hierarchy_scope.

Section ModCRT.

  Context (m n : nat) (hm : (0 < m)%nat) (hn : (0 < n)%nat)
    (c : int_coprime (int_of_nat m) (int_of_nat n)).

  Local Notation M := (int_of_nat m).
  Local Notation N := (int_of_nat n).

  (** * 1. The map *)

  Definition zmod_crt_map : zmod (M * N) -> zmod M * zmod N
    := qr_rec (multiples_of (M * N)) (crt_map (multiples_of M) (multiples_of N))
         (fun x d => path_prod'
            (qr_class_ideal _ x (multiples_of_trans _ _ _ (multiples_of_mult_self_r M N) d))
            (qr_class_ideal _ x (multiples_of_trans _ _ _ (multiples_of_mult_self_l N M) d))).

  Global Instance isringhom_zmod_crt_map : IsRingHom zmod_crt_map := _.

  Example zmod_crt_map_class (x : Int)
    : zmod_crt_map (zmod_class _ x) = (zmod_class M x, zmod_class N x) := idpath.

  (** * 2. The inverse *)

  Definition zmod_crt_inv (w : zmod M * zmod N) : zmod (M * N)
    := zmod_class (M * N) (int_crt_solution M N (int_of_nat (zmod_residue m hm (fst w)).1)
                                                 (int_of_nat (zmod_residue n hn (snd w)).1)).

  (** The solution for the residues of [x] is congruent to [x]. *)
  Lemma zmod_crt_inv_map (q : zmod (M * N)) : zmod_crt_inv (zmod_crt_map q) = q.
  Proof.
    revert q. srapply (Quotient_ind_hprop _ _). intro x.
    apply (snd (zmod_path_iff _ _ _)).
    change (multiples_of (M * N) (int_crt_solution M N (int_of_nat (int_residue m x))
                                    (int_of_nat (int_residue n x)) - x)).
    apply (int_coprime_mult_divides M N _ c).
    - refine (transport (multiples_of M) _
                (multiples_of_plus _ _ _ (int_crt_solution_l M N c
                   (int_of_nat (int_residue m x)) (int_of_nat (int_residue n x)))
                   (multiples_of_neg _ _ (int_residue_spec m hm x)))).
      cring_paths.
    - refine (transport (multiples_of N) _
                (multiples_of_plus _ _ _ (int_crt_solution_r M N c
                   (int_of_nat (int_residue m x)) (int_of_nat (int_residue n x)))
                   (multiples_of_neg _ _ (int_residue_spec n hn x)))).
      cring_paths.
  Qed.

  Lemma zmod_crt_map_inv (w : zmod M * zmod N) : zmod_crt_map (zmod_crt_inv w) = w.
  Proof.
    destruct w as [u v]. apply path_prod'.
    - refine (_ @ zmod_of_residue m hm u). apply (snd (zmod_path_iff _ _ _)).
      exact (int_crt_solution_l M N c _ _).
    - refine (_ @ zmod_of_residue n hn v). apply (snd (zmod_path_iff _ _ _)).
      exact (int_crt_solution_r M N c _ _).
  Qed.

  (** * 3. The ring equivalence *)

  Definition zmod_crt_equiv : zmod (M * N) <~> zmod M * zmod N
    := equiv_adjointify zmod_crt_map zmod_crt_inv zmod_crt_map_inv zmod_crt_inv_map.

  Global Instance isringhom_zmod_crt_inv : IsRingHom zmod_crt_inv
    := isringhom_inverse (IsEquiv0 := equiv_isequiv zmod_crt_equiv) zmod_crt_map.

End ModCRT.

Example zmod_crt_inv_3_5
  : zmod_eqb (3%int * 5%int)
      (zmod_crt_inv 3 5 _ _ (zmod_class 3%int 2%int, zmod_class 5%int 3%int))
      (zmod_class (3%int * 5%int) 8%int) = true
  := idpath.
