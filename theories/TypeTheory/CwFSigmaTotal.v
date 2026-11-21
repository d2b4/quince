(** Σ-pairs with their types. For a Σ-structure on a cwf, a pair of a
    type [X] in [W] and a type [Y] in [W.X] indexes the Σ-type
    [Σ(X, Y)]; a pairing at one index and a pairing at another are equal
    with their types when the indices are equal and the components are,
    each with its type, and conversely. The index of [A] and [B] at a
    substitution [s : W -> Γ] is [(A[s], B[s⁺])]; substituting along
    [v : Z -> W] gives [(A[s][v], B[s⁺][v⁺])], which is the index at
    [v · s], since [(v · s)⁺ = v⁺ · s⁺]. Pairing is stable under
    substitution with its type: [⟨a, b⟩[v] = ⟨a[v], b[v]⟩] at the
    substituted index.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 26 (page 36): the substitution law
    [Σ(A, B)[γ] = Σ(A[γ], B[⟨γ ∘ p, q⟩])] and the stability of pairing
    there, restated for terms taken with their types.

    Contents:
    1. Indices of Σ-types
    2. Pairs with their types
    3. Indices along substitutions

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFWeakenComp CwFSigma.

Section SigmaTotal.

  Context `{Funext} {C : PreCategory} (M : CwF C) (S : SigmaStr M).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).

  (** * 1. Indices of Σ-types *)

  (** A type [X] in [W] with a type [Y] in [W.X]. *)
  Definition SigIdx (W : C) : Type := {X : Ty W & Ty (cwf_ext M W X)}.

  (** The index of [A] and [B] at [s]: [(A[s], B[s⁺])]. *)
  Definition sig_idx_at {Γ W : C} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)) (s : hom W Γ) : SigIdx W
    := (ty_subst Ty s A; ty_subst Ty (cwf_weaken M s A) B).

  Example sig_idx_at_fst {Γ W : C} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)) (s : hom W Γ)
    : (sig_idx_at A B s).1 = ty_subst Ty s A := idpath.

  (** A pairing with its type, a term in [W]. *)
  Definition sig_total {W : C} (x : SigIdx W) (y : sig_tm_pairs M x.1 x.2) : TT W
    := (sig_ty S x.1 x.2; sig_pair S y).

  Example sig_total_ty {W : C} (x : SigIdx W) (y : sig_tm_pairs M x.1 x.2)
    : (sig_total x y).1 = sig_ty S x.1 x.2 := idpath.

  (** * 2. Pairs with their types *)

  (** Pairings at equal indices are equal when their components are. *)
  Lemma sig_total_path {W : C} {x1 x2 : SigIdx W} (e : x1 = x2)
    (y1 : sig_tm_pairs M x1.1 x1.2) (y2 : sig_tm_pairs M x2.1 x2.2)
    (ea : ((x1.1; y1.1) : TT W) = (x2.1; y2.1))
    (eb : ((ty_subst Ty (cwf_inst M y1.1) x1.2; y1.2) : TT W)
          = (ty_subst Ty (cwf_inst M y2.1) x2.2; y2.2))
    : sig_total x1 y1 = sig_total x2 y2.
  Proof.
    destruct e. destruct y1 as [a1 b1], y2 as [a2 b2]; cbn in ea, eb.
    pose proof (total_path_transport M idpath a1 a2 ea) as ea'; cbn in ea'. destruct ea'.
    pose proof (total_path_transport M idpath b1 b2 eb) as eb'; cbn in eb'. destruct eb'.
    reflexivity.
  Qed.

  (** Conversely, equal pairings at equal indices have equal components. *)
  Lemma sig_total_path_inv {W : C} {x1 x2 : SigIdx W} (e : x1 = x2)
    (y1 : sig_tm_pairs M x1.1 x1.2) (y2 : sig_tm_pairs M x2.1 x2.2)
    (f : sig_total x1 y1 = sig_total x2 y2)
    : (((x1.1; y1.1) : TT W) = (x2.1; y2.1))
      * (((ty_subst Ty (cwf_inst M y1.1) x1.2; y1.2) : TT W)
         = (ty_subst Ty (cwf_inst M y2.1) x2.2; y2.2)).
  Proof.
    destruct e.
    pose proof (total_path_transport M idpath _ _ f) as f'; cbn in f'.
    pose proof (@equiv_inj _ _ _ (sig_pair_equiv _ S W x1.1 x1.2) _ _ f') as g. destruct g.
    exact (idpath, idpath).
  Qed.

  (** * 3. Indices along substitutions *)

  (** [(A[s][v], B[s⁺][v⁺])] is the index at [v · s]. *)
  Definition sig_idx_at_comp {Γ W Z : C} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)) (v : hom Z W)
    (s : hom W Γ)
    : sig_idx_at A B (cat_comp v s)
      = sig_idx_at (ty_subst Ty s A) (ty_subst Ty (cwf_weaken M s A) B) v.
  Proof.
    srapply path_sigma'.
    - exact (ty_subst_comp Ty v s A).
    - refine (transport_ext_ty_subst M _ _ _ @ _).
      exact (ap (fun k => ty_subst Ty k B) (cwf_weaken_comp M v s A) @ ty_subst_comp Ty _ _ B).
  Defined. (* computes: its first component is [ty_subst_comp] *)

  Example sig_idx_at_comp_fst {Γ W Z : C} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)) (v : hom Z W)
    (s : hom W Γ)
    : (sig_idx_at_comp A B v s)..1 = ty_subst_comp Ty v s A.
  Proof. apply pr1_path_sigma. Qed.

  (** [⟨a, b⟩[v] = ⟨a[v], b[v]⟩], with the types. *)
  Lemma sig_total_subst {W Z : C} (v : hom Z W) (x : SigIdx W) (y : sig_tm_pairs M x.1 x.2)
    : total_tm_fmor M v (sig_total x y)
      = sig_total (sig_idx_at x.1 x.2 v) (sig_tm_pairs_subst M v y).
  Proof.
    exact (path_sigma' _ (sig_ty_subst _ S W Z v x.1 x.2) (sig_pair_subst _ S W Z v x.1 x.2 y)).
  Qed.

End SigmaTotal.
