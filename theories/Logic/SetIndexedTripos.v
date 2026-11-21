(** Hyland, Johnstone and Pitts's triposes over sets. A set-indexed
    tripos ([IsSetTripos]) has a Heyting preorder [P I] for each set
    [I], reindexing [f^*] along every function, functorial up to the
    fibres' equivalence, adjoints [∃f ⊣ f^* ⊣ ∀f] along every function,
    [f^*] preserving implication, the Beck condition for [∀] along every
    pullback square ([IsSetPullback] of [Logic/SetPullback]), and a
    generic predicate.

    Derived here: [f^*] preserves [⊤], [∧], [⊥] and [∨]
    ([st_rx_top], [st_rx_meet], [st_rx_bot], [st_rx_join]); the Beck
    condition holds in both directions for [∀] ([st_all_bc_le]) and,
    "by taking left adjoints" (the transposed square), for [∃]
    ([st_ex_bc], [st_ex_bc_le]).

    Original, following Hyland, Johnstone and Pitts, "Tripos theory",
    Math. Proc. Camb. Phil. Soc. 88 (1980), 205-232, Definition 1.2,
    p. 207, read in the authors' copy. Differences: the sets are the
    h-sets of a universe; the Beck condition is required as one
    inequality, [∀k h^*φ ⊢ f^*∀g φ], the other following from the
    adjunctions; pseudo-functoriality is that of an indexed preorder
    ([Logic/Hyperdoctrine]); and the generic predicate is a
    [GenericPredicate] ([Logic/GenericPredicate]) over the category of
    sets, with the codes chosen, as the paper interprets condition
    (iii).

    Contents:
    1. Triposes over sets
    2. Reindexing preserves the lattice operations
    3. The Beck conditions
    4. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category.
From Quince.Logic Require Import HeytingPreorder Hyperdoctrine GenericPredicate SetPullback.

Local Open Scope hierarchy_scope.

(** * 1. Triposes over sets *)

Section SetTripos.

  Context `{Funext} {P : HSet -> Type} `{forall I, Le (P I), forall I, Meet (P I), forall I, Join (P I),
      forall I, Top (P I), forall I, Bot (P I)}
    (imp0 : forall I : HSet, P I -> P I -> P I)
    (rx0 : forall I J : HSet, (I -> J) -> P J -> P I)
    (ex0 all0 : forall I J : HSet, (I -> J) -> P I -> P J)
    {S : HSet} (σ : P S).

  Local Notation rx := (rx0 _ _).
  Local Notation ex := (ex0 _ _).
  Local Notation all := (all0 _ _).
  Local Notation imp := (imp0 _).

  (** Definition 1.2 of Hyland, Johnstone and Pitts. *)
  Record IsSetTripos := {
    st_indexed : IsIndexedPreorder (C := hset_precategory) P rx0 ;
    st_heyting : forall I : HSet, IsHeytingPreorder (P I) (imp0 I) ;
    st_ex_adj : forall {I J : HSet} (f : I -> J) (x : P I) (y : P J),
      ex f x ≤ y <-> x ≤ rx f y ;
    st_all_adj : forall {I J : HSet} (f : I -> J) (x : P I) (y : P J),
      y ≤ all f x <-> rx f y ≤ x ;
    st_rx_imp : forall {I J : HSet} (f : I -> J) (x y : P J),
      imp (rx f x) (rx f y) ≤ rx f (imp x y) ;
    st_all_bc : forall {I J K Q : HSet} (f : I -> K) (g : J -> K) (k : Q -> I) (h : Q -> J),
      IsSetPullback f g k h -> forall x : P J, all k (rx h x) ≤ rx f (all g x) ;
    st_generic : GenericPredicate (C := hset_precategory) rx0 σ }.

End SetTripos.

Arguments st_indexed {_ P _ _ _ _ _ imp0 rx0 ex0 all0 S σ} _.
Arguments st_heyting {_ P _ _ _ _ _ imp0 rx0 ex0 all0 S σ} _ I.
Arguments st_ex_adj {_ P _ _ _ _ _ imp0 rx0 ex0 all0 S σ} _ {I J} f x y.
Arguments st_all_adj {_ P _ _ _ _ _ imp0 rx0 ex0 all0 S σ} _ {I J} f x y.
Arguments st_rx_imp {_ P _ _ _ _ _ imp0 rx0 ex0 all0 S σ} _ {I J} f x y.
Arguments st_all_bc {_ P _ _ _ _ _ imp0 rx0 ex0 all0 S σ} _ {I J K Q} f g k h _ x.
Arguments st_generic {_ P _ _ _ _ _ imp0 rx0 ex0 all0 S σ} _.

Section SetTriposLaws.

  Context `{Funext} {P : HSet -> Type} `{forall I, Le (P I), forall I, Meet (P I),
      forall I, Join (P I), forall I, Top (P I), forall I, Bot (P I)}
    {imp0 : forall I : HSet, P I -> P I -> P I}
    {rx0 : forall I J : HSet, (I -> J) -> P J -> P I}
    {ex0 all0 : forall I J : HSet, (I -> J) -> P I -> P J}
    {S : HSet} {σ : P S} (T : IsSetTripos imp0 rx0 ex0 all0 σ).

  Local Notation rx := (rx0 _ _).
  Local Notation ex := (ex0 _ _).
  Local Notation all := (all0 _ _).
  Local Notation imp := (imp0 _).

  Local Instance st_heyting_fibre (I : HSet) : IsHeytingPreorder (P I) (imp0 I) := st_heyting T I.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).

  Lemma st_rx_mono {I J : HSet} (f : I -> J) {x y : P J} : x ≤ y -> rx f x ≤ rx f y.
  Proof. exact (ipo_mono (st_indexed T) (f : hom (A := hset_precategory) I J)). Qed.

  Lemma st_ex_unit {I J : HSet} (f : I -> J) (x : P I) : x ≤ rx f (ex f x).
  Proof. exact (fst (st_ex_adj T f x _) (le_refl _)). Qed.

  Lemma st_ex_counit {I J : HSet} (f : I -> J) (y : P J) : ex f (rx f y) ≤ y.
  Proof. exact (snd (st_ex_adj T f _ y) (le_refl _)). Qed.

  Lemma st_all_unit {I J : HSet} (f : I -> J) (y : P J) : y ≤ all f (rx f y).
  Proof. exact (snd (st_all_adj T f _ y) (le_refl _)). Qed.

  Lemma st_all_counit {I J : HSet} (f : I -> J) (x : P I) : rx f (all f x) ≤ x.
  Proof. exact (fst (st_all_adj T f x _) (le_refl _)). Qed.

  Lemma st_ex_mono {I J : HSet} (f : I -> J) {x y : P I} : x ≤ y -> ex f x ≤ ex f y.
  Proof. intro l. exact (snd (st_ex_adj T f _ _) (le_trans l (st_ex_unit f y))). Qed.

  Lemma st_all_mono {I J : HSet} (f : I -> J) {x y : P I} : x ≤ y -> all f x ≤ all f y.
  Proof. intro l. exact (snd (st_all_adj T f _ _) (le_trans (st_all_counit f x) l)). Qed.

  (** [(g ∘ h)^*] and [h^* ∘ g^*] agree. *)
  Lemma st_rx_comp_le {I J K : HSet} (h : I -> J) (g : J -> K) (x : P K)
    : rx (fun i => g (h i)) x ≤ rx h (rx g x).
  Proof. exact (ipo_comp_le (st_indexed T) (h : hom (A := hset_precategory) I J) g x). Qed.

  Lemma st_rx_le_comp {I J K : HSet} (h : I -> J) (g : J -> K) (x : P K)
    : rx h (rx g x) ≤ rx (fun i => g (h i)) x.
  Proof. exact (ipo_le_comp (st_indexed T) (h : hom (A := hset_precategory) I J) g x). Qed.

  Lemma st_rx_path {I J : HSet} {f f' : I -> J} (e : forall i, f i = f' i) (x : P J)
    : rx f x ≤ rx f' x.
  Proof.
    pose proof (path_forall _ _ e) as p. destruct p. exact (le_refl _).
  Qed.

  (** * 2. Reindexing preserves the lattice operations *)

  Lemma st_rx_top {I J : HSet} (f : I -> J) : ⊤ ≤ rx f ⊤.
  Proof. exact (fst (st_ex_adj T f ⊤ ⊤) (hpo_top _)). Qed.

  Lemma st_rx_meet {I J : HSet} (f : I -> J) (x y : P J) : rx f x ⊓ rx f y ≤ rx f (x ⊓ y).
  Proof.
    apply (fst (st_ex_adj T f _ _)). apply hpo_meet_intro.
    - exact (le_trans (st_ex_mono f (hpo_meet_l _ _)) (st_ex_counit f x)).
    - exact (le_trans (st_ex_mono f (hpo_meet_r _ _)) (st_ex_counit f y)).
  Qed.

  Lemma st_rx_bot {I J : HSet} (f : I -> J) : rx f ⊥ ≤ ⊥.
  Proof. exact (fst (st_all_adj T f ⊥ ⊥) (hpo_bot _)). Qed.

  Lemma st_rx_join {I J : HSet} (f : I -> J) (x y : P J) : rx f (x ⊔ y) ≤ rx f x ⊔ rx f y.
  Proof.
    apply (fst (st_all_adj T f _ _)). apply hpo_join_elim.
    - exact (snd (st_all_adj T f _ x) (hpo_join_l _ _)).
    - exact (snd (st_all_adj T f _ y) (hpo_join_r _ _)).
  Qed.

  (** * 3. The Beck conditions *)

  Section Square.

    Context {I J K Q : HSet} {f : I -> K} {g : J -> K} {k : Q -> I} {h : Q -> J}
      (pb : IsSetPullback f g k h).

    (** Reindexing along the two sides of the square agrees. *)
    Lemma st_rx_square_le (z : P K) : rx k (rx f z) ≤ rx h (rx g z).
    Proof.
      exact (le_trans (st_rx_le_comp k f z)
        (le_trans (st_rx_path pb.1 z) (st_rx_comp_le h g z))).
    Qed.

    Lemma st_rx_square_ge (z : P K) : rx h (rx g z) ≤ rx k (rx f z).
    Proof.
      exact (le_trans (st_rx_le_comp h g z)
        (le_trans (st_rx_path (fun q => (pb.1 q)^) z) (st_rx_comp_le k f z))).
    Qed.

    (** The other half of the Beck condition for [∀], from the square
        commuting. *)
    Lemma st_all_bc_le (x : P J) : rx f (all g x) ≤ all k (rx h x).
    Proof.
      apply (snd (st_all_adj T k _ _)).
      exact (le_trans (st_rx_square_le _) (st_rx_mono h (st_all_counit g x))).
    Qed.

    (** The Beck condition for [∃], from the one for [∀] on the
        transposed square. *)
    Theorem st_ex_bc (x : P J) : rx f (ex g x) ≤ ex k (rx h x).
    Proof.
      apply (fst (st_all_adj T f _ _)). apply (snd (st_ex_adj T g _ _)).
      refine (le_trans _ (st_all_bc T g f h k (issetpullback_flip pb) _)).
      exact (snd (st_all_adj T h _ x) (st_ex_unit k (rx h x))).
    Qed.

    Lemma st_ex_bc_le (x : P J) : ex k (rx h x) ≤ rx f (ex g x).
    Proof.
      apply (snd (st_ex_adj T k _ _)).
      exact (le_trans (st_rx_mono h (st_ex_unit g x)) (st_rx_square_ge _)).
    Qed.

  End Square.

End SetTriposLaws.


(** * 4. Examples *)

Section Examples.

  Context `{Funext} {P : HSet -> Type} `{forall I, Le (P I), forall I, Meet (P I),
      forall I, Join (P I), forall I, Top (P I), forall I, Bot (P I)}
    {imp0 : forall I : HSet, P I -> P I -> P I}
    {rx0 : forall I J : HSet, (I -> J) -> P J -> P I}
    {ex0 all0 : forall I J : HSet, (I -> J) -> P I -> P J}
    {S : HSet} {σ : P S} (T : IsSetTripos imp0 rx0 ex0 all0 σ).

  (** The Beck condition on the square of [f] over [f] and the
      identity. *)
  Example st_all_bc_id {I K : HSet} (f : I -> K) (x : P K)
    : all0 I I idmap (rx0 I K f x) ≤ rx0 I K f (all0 K K idmap x)
    := st_all_bc T f idmap idmap f (issetpullback_id f) x.

End Examples.
