(** Clopens of the Stone space (Stone's representation theorem, (b)).
    A homomorphism into [Bool] is [true] on a join exactly when it is
    [true] on one of its terms, so the basic open of a finite join is
    the union of the basic opens of its terms ([stone_basic_join],
    [stone_basic_list_join]). A clopen [U] is covered by the basic
    opens inside it and those inside its complement; by Topology/
    Stone's [compact_stone] finitely many suffice, and [U] is the basic
    open of the join of those inside it ([stone_clopen]). So [a ↦ â] is
    an equivalence of [A] with the clopens of its Stone space
    ([isequiv_stone_clopen_of], under [Univalence]), injective by
    [stone_injective]; with [stone_basic_meet], [stone_basic_join] and
    [stone_basic_compl] it preserves the operations. This is Gehrke and
    van Gool's Corollary 3.41, every Boolean algebra isomorphic to the
    algebra of clopens of its dual space, with the Boolean prime ideal
    theorem as the hypothesis [HasPrimeFilters] in place of their
    Theorem 3.10, under [ExcludedMiddle] and [Funext] as well; the
    clopens are a type, not given a Boolean algebra structure, and the
    operations are preserved pointwise.

    Original, following Gehrke and van Gool, *Topological Duality for
    Distributive Lattices*, arXiv:2203.03286v5, Corollary 3.41 (p. 73).

    Contents:
    1. Basic opens of joins
    2. Clopens are basic
    3. The representation
    4. Examples

    Layer: Topology.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Universes.HSet Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Lattice BooleanAlgebra LatticeHom
  Subsets.
From Quince.Topology Require Import Space Compact Stone.

Local Open Scope hierarchy_scope.

Section StoneClopen.

  Context {A : Type} `{IsBooleanAlgebra A}.

  (** * 1. Basic opens of joins *)

  Lemma stone_basic_join (a b : A) (p : stone_space)
    : stone_basic (a ⊔ b) p <-> merely (stone_basic a p + stone_basic b p)%type.
  Proof.
    cbn. rewrite latticehom_join. split.
    - destruct (p.1 a). 1: intros _; exact (tr (inl idpath)).
      intro e. exact (tr (inr e)).
    - intro m. strip_truncations. destruct m as [e | e]; rewrite e.
      + reflexivity.
      + by destruct (p.1 a).
  Qed.

  Lemma stone_basic_list_join {I : Type} (c : I -> A) (l : list I) (p : stone_space)
    : stone_basic (list_join c l) p <-> merely {i : I & (InList i l * stone_basic (c i) p)%type}.
  Proof.
    split.
    - intro e. exact (tr (latticehom_list_join_true p.1 c l e)).
    - intro m. strip_truncations. destruct m as [a [al u]].
      exact (latticehom_list_join_intro p.1 c l a al u).
  Qed.

  (** * 2. Clopens are basic *)

  Context `{!HasPrimeFilters A}.

  (** A clopen is a union of basic opens inside it and is covered, with
      the basic opens inside its complement, by finitely many of them;
      it is the basic open of the join of those inside it. *)
  Theorem stone_clopen `{ExcludedMiddle} `{Funext} (U : stone_space -> HProp)
    (oU : is_open U) (cU : closed U)
    : merely {a : A & forall p, U p <-> stone_basic a p}.
  Proof.
    pose (J := {a : A & (subset (stone_basic a) U + subset (stone_basic a) (complement U))%type}).
    pose (V := fun j : J => stone_basic j.1).
    assert (cov : covers V ⊤).
    { intros p _. destruct (LEM (U p) _) as [u | nu].
      - pose proof (oU p u) as b. strip_truncations. destruct b as [a [ba sa]].
        exact (tr ((a; inl sa); ba)).
      - pose proof (cU p nu) as b. strip_truncations. destruct b as [a [ba sa]].
        exact (tr ((a; inr sa); ba)). }
    pose proof (compact_stone J V (fun j => is_open_stone_basic j.1) cov) as m.
    strip_truncations. destruct m as [l cl].
    pose (d := fun j : J => match j.2 with inl _ => j.1 | inr _ => ⊥ end).
    refine (tr (list_join d l; _)).
    intro p. split.
    - intro u. apply (snd (stone_basic_list_join d l p)).
      pose proof (cl p tt) as m. strip_truncations. destruct m as [[a [s | s]] [al v]].
      + exact (tr ((a; inl s); (al, v))).
      + destruct (s p v u).
    - intro e. destruct (latticehom_list_join_true p.1 d l e) as [[a [s | s]] [al v]].
      + exact (s p v).
      + cbn in v. rewrite latticehom_bot in v. discriminate v.
  Qed.

  (** * 3. The representation *)

  Definition stone_clopens `{Funext} : Type
    := {U : stone_space -> HProp & (is_open U * closed U)%type}.

  Definition stone_clopen_of `{Funext} (a : A) : stone_clopens
    := (stone_basic a; (is_open_stone_basic a, closed_stone_basic a)).

  (** Stone's representation: [a ↦ â] is an equivalence of [A] with the
      clopens of its Stone space, preserving meets ([stone_basic_meet]),
      joins ([stone_basic_join]) and complements ([stone_basic_compl]). *)
  Theorem isequiv_stone_clopen_of `{ExcludedMiddle} `{Univalence} : IsEquiv stone_clopen_of.
  Proof.
    apply isequiv_surj_emb.
    - apply BuildIsSurjection. intros [U [oU cU]].
      pose proof (stone_clopen U oU cU) as m. strip_truncations. destruct m as [a e].
      refine (tr (a; _)). apply path_sigma_hprop.
      exact (path_subset _ _ (fun p u => snd (e p) u) (fun p u => fst (e p) u)).
    - apply isembedding_isinj_hset. intros a b e.
      pose proof (ap pr1 e) as e'. cbn in e'.
      apply stone_injective. intro p. split; intro u.
      + exact (transport (fun W : stone_space -> HProp => W p) e' u).
      + exact (transport (fun W : stone_space -> HProp => W p) e'^ u).
  Qed.

End StoneClopen.

(** * 4. Examples *)

Example stone_clopen_of_basic `{Funext} {A : Type} `{IsBooleanAlgebra A} (a : A)
  : (stone_clopen_of a).1 = stone_basic a
  := idpath.
