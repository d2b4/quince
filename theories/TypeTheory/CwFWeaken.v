(** Weakening and instantiation of substitutions in a category with
    families. A substitution [u : Δ -> Γ.A] is determined by its
    projection [u · p] and its term [q[u]], read as a term in [Δ]
    together with its type; that term is [q] substituted along [u], so
    composing [v · u] substitutes it along [v]. From this,
    [v · ⟨s, a⟩ = ⟨v · s, a[v]⟩]. For [s : Δ -> Γ] the weakening
    [s⁺ = ⟨p · s, q⟩ : Δ.A[s] -> Γ.A] and for a term [a] of [A] the
    instantiation [⟨id, a⟩ : Γ -> Γ.A] satisfy
    [s · ⟨id, a⟩ = ⟨id, a[s]⟩ · s⁺], so a type [B] in [Γ.A] has
    [B[⟨id, a⟩][s] = B[s⁺][⟨id, a[s]⟩]]; [⟨id, u⟩ · s⁺ = ⟨s, u⟩]; and
    [⟨id, q⟩ · p⁺ = id]. In
    the families model [s⁺] is [(δ, x) ↦ (s δ, x)] and [⟨id, a⟩] is
    [γ ↦ (γ, a γ)].

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definitions 26 and 28 (pages 36 and 40), whose
    [Σ(A, B)[γ] = Σ(A[γ], B[⟨γ ∘ p, q⟩])] and [B[⟨id, a⟩]] use these
    substitutions; the equations relating them are the ones the
    stability of pairing and application and the η law need.

    Contents:
    1. Substitutions into a comprehension, by their terms
    2. Weakening and instantiation
    3. In the families model

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF CwFFamilies NaturalModelCwF.

Section Weaken.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** * 1. Substitutions into a comprehension, by their terms *)

  (** The term [q[u]] of [u : Δ -> Γ.A], with its type. *)
  Definition cwf_ext_tm {Γ Δ : C} {A : Ty Γ} (u : hom Δ (cwf_ext M Γ A)) : total_tm_ob M Δ
    := (ty_subst Ty (cwf_ext_mor M u).1 A; (cwf_ext_mor M u).2).

  Example cwf_ext_tm_ty {Γ Δ : C} {A : Ty Γ} (u : hom Δ (cwf_ext M Γ A))
    : (cwf_ext_tm u).1 = ty_subst Ty (cat_comp u (cwf_p M Γ A)) A := idpath.

  Lemma total_transport {Δ : C} {B B' : Ty Δ} (e : B = B') (b : Tm (Δ; B'))
    : ((B; transport (fun B'' => Tm (Δ; B'')) e^ b) : total_tm_ob M Δ) = (B'; b).
  Proof. destruct e. reflexivity. Qed.

  (** Terms of two types equal with their types are equal along any path of the types. *)
  Lemma total_path_transport {Δ : C} {B B' : Ty Δ} (e : B = B') (b : Tm (Δ; B))
    (b' : Tm (Δ; B')) (f : ((B; b) : total_tm_ob M Δ) = (B'; b'))
    : transport (fun B'' => Tm (Δ; B'')) e b = b'.
  Proof.
    refine (_ @ f..2).
    exact (ap (fun r => transport (fun B'' => Tm (Δ; B'')) r b) (path_ishprop e f..1)).
  Qed.

  (** [q[u]] is [q] substituted along [u]. *)
  Lemma cwf_ext_tm_subst {Γ Δ : C} {A : Ty Γ} (u : hom Δ (cwf_ext M Γ A))
    : cwf_ext_tm u = total_tm_fmor M u (cwf_total_el M Γ A).
  Proof. exact (total_transport (ty_subst_comp Ty u (cwf_p M Γ A) A) _). Qed.

  Lemma cwf_ext_tm_pair {Γ Δ : C} {A : Ty Γ} (s : hom Δ Γ) (a : Tm (Δ; ty_subst Ty s A))
    : cwf_ext_tm (cwf_pair M s a) = (ty_subst Ty s A; a).
  Proof.
    exact (ap (fun x : {s' : hom Δ Γ & Tm (Δ; ty_subst Ty s' A)} =>
                 ((ty_subst Ty x.1 A; x.2) : total_tm_ob M Δ)) (cwf_ext_mor_pair M s a)).
  Qed.

  (** Two substitutions into [Γ.A] are equal when their projections and terms are. *)
  Lemma path_cwf_ext {Γ Δ : C} {A : Ty Γ} (u v : hom Δ (cwf_ext M Γ A))
    (e : cat_comp u (cwf_p M Γ A) = cat_comp v (cwf_p M Γ A)) (f : cwf_ext_tm u = cwf_ext_tm v)
    : u = v.
  Proof.
    apply (@equiv_inj _ _ _ (cwf_ext_equiv M Γ A Δ)).
    change (cwf_ext_mor M u = cwf_ext_mor M v).
    change ((cwf_ext_mor M u).1 = (cwf_ext_mor M v).1) in e. unfold cwf_ext_tm in f.
    destruct (cwf_ext_mor M u) as [s a], (cwf_ext_mor M v) as [s' a']; cbn in *.
    destruct e. apply ap. exact (total_path_transport idpath a a' f).
  Qed.

  Lemma cwf_ext_tm_comp {Γ Δ Θ : C} {A : Ty Γ} (v : hom Θ Δ) (u : hom Δ (cwf_ext M Γ A))
    : cwf_ext_tm (cat_comp v u) = total_tm_fmor M v (cwf_ext_tm u).
  Proof.
    refine (cwf_ext_tm_subst _ @ _ @ ap (total_tm_fmor M v) (cwf_ext_tm_subst u)^).
    exact (total_tm_fmor_comp M u v _).
  Qed.

  (** [v · ⟨s, a⟩ = ⟨v · s, a[v]⟩]. *)
  Lemma cwf_pair_comp {Γ Δ Θ : C} {A : Ty Γ} (v : hom Θ Δ) (s : hom Δ Γ)
    (a : Tm (Δ; ty_subst Ty s A))
    : cat_comp v (cwf_pair M s a)
      = cwf_pair M (cat_comp v s)
          (transport (fun B => Tm (Θ; B)) (ty_subst_comp Ty v s A)^ (tm_subst Ty Tm v a)).
  Proof.
    apply path_cwf_ext.
    - exact (assoc' v _ _ @ ap (cat_comp v) (cwf_p_pair M s a) @ (cwf_p_pair M _ _)^).
    - refine (cwf_ext_tm_comp v _ @ ap (total_tm_fmor M v) (cwf_ext_tm_pair s a) @ _).
      exact (cwf_ext_tm_pair _ _ @ total_transport _ _)^.
  Qed.

  (** * 2. Weakening and instantiation *)

  (** [⟨id, a⟩ : Γ -> Γ.A]. *)
  Definition cwf_inst {Γ : C} {A : Ty Γ} (a : Tm (Γ; A)) : hom Γ (cwf_ext M Γ A)
    := cwf_pair M (cat_id Γ) (transport (fun B => Tm (Γ; B)) (ty_subst_id Ty A)^ a).

  Lemma cwf_p_inst {Γ : C} {A : Ty Γ} (a : Tm (Γ; A))
    : cat_comp (cwf_inst a) (cwf_p M Γ A) = cat_id Γ.
  Proof. exact (cwf_p_pair M _ _). Qed.

  Lemma cwf_ext_tm_inst {Γ : C} {A : Ty Γ} (a : Tm (Γ; A)) : cwf_ext_tm (cwf_inst a) = (A; a).
  Proof. exact (cwf_ext_tm_pair _ _ @ total_transport _ _). Qed.

  (** [s⁺ = ⟨p · s, q⟩ : Δ.A[s] -> Γ.A]. *)
  Definition cwf_weaken {Γ Δ : C} (s : hom Δ Γ) (A : Ty Γ)
    : hom (cwf_ext M Δ (ty_subst Ty s A)) (cwf_ext M Γ A)
    := cwf_pair M (cat_comp (cwf_p M Δ (ty_subst Ty s A)) s)
         (transport (fun B => Tm (cwf_ext M Δ (ty_subst Ty s A); B))
            (ty_subst_comp Ty (cwf_p M Δ (ty_subst Ty s A)) s A)^ (cwf_q M Δ (ty_subst Ty s A))).

  Lemma cwf_p_weaken {Γ Δ : C} (s : hom Δ Γ) (A : Ty Γ)
    : cat_comp (cwf_weaken s A) (cwf_p M Γ A) = cat_comp (cwf_p M Δ (ty_subst Ty s A)) s.
  Proof. exact (cwf_p_pair M _ _). Qed.

  Lemma cwf_ext_tm_weaken {Γ Δ : C} (s : hom Δ Γ) (A : Ty Γ)
    : cwf_ext_tm (cwf_weaken s A) = cwf_total_el M Δ (ty_subst Ty s A).
  Proof. exact (cwf_ext_tm_pair _ _ @ total_transport _ _). Qed.

  (** [s · ⟨id, a⟩ = ⟨id, a[s]⟩ · s⁺]: both are [⟨s, a[s]⟩]. *)
  Theorem cwf_inst_subst {Γ Δ : C} (s : hom Δ Γ) {A : Ty Γ} (a : Tm (Γ; A))
    : cat_comp s (cwf_inst a) = cat_comp (cwf_inst (tm_subst Ty Tm s a)) (cwf_weaken s A).
  Proof.
    apply path_cwf_ext.
    - refine (assoc' _ _ _ @ ap (cat_comp s) (cwf_p_inst a) @ id_right s @ _).
      refine (_ @ (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_weaken s A))^).
      exact ((id_left s)^ @ ap (fun x => cat_comp x s) (cwf_p_inst _)^ @ assoc' _ _ _).
    - refine (cwf_ext_tm_comp s _ @ ap (total_tm_fmor M s) (cwf_ext_tm_inst a) @ _).
      refine (_ @ (cwf_ext_tm_comp _ _ @ ap (total_tm_fmor M _) (cwf_ext_tm_weaken s A))^).
      exact ((cwf_ext_tm_inst (tm_subst Ty Tm s a))^ @ cwf_ext_tm_subst _).
  Qed.

  (** [B[⟨id, a⟩][s] = B[s⁺][⟨id, a[s]⟩]]. *)
  Definition cwf_inst_subst_ty {Γ Δ : C} (s : hom Δ Γ) {A : Ty Γ} (a : Tm (Γ; A))
    (B : Ty (cwf_ext M Γ A))
    : ty_subst Ty s (ty_subst Ty (cwf_inst a) B)
      = ty_subst Ty (cwf_inst (tm_subst Ty Tm s a)) (ty_subst Ty (cwf_weaken s A) B)
    := (ty_subst_comp Ty s (cwf_inst a) B)^ @ ap (fun u => ty_subst Ty u B) (cwf_inst_subst s a)
         @ ty_subst_comp Ty _ _ B.

  (** [⟨id, q⟩ · p⁺ = id]. *)
  Lemma cwf_inst_q_weaken {Γ : C} (A : Ty Γ)
    : cat_comp (cwf_inst (cwf_q M Γ A)) (cwf_weaken (cwf_p M Γ A) A) = cat_id (cwf_ext M Γ A).
  Proof.
    apply path_cwf_ext.
    - exact (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_weaken _ A) @ assoc _ _ _
               @ ap (fun x => cat_comp x _) (cwf_p_inst _)).
    - refine (cwf_ext_tm_comp _ _ @ ap (total_tm_fmor M _) (cwf_ext_tm_weaken _ A) @ _).
      exact ((cwf_ext_tm_subst _)^ @ cwf_ext_tm_inst _ @ (cwf_ext_tm_subst _ @ total_tm_fmor_id M _ _)^).
  Qed.

  (** [g⁺ ∘ ⟨id, u⟩ = ⟨g, u⟩]. *)
  Lemma cwf_inst_weaken {Γ Δ : C} (g : hom Δ Γ) {A : Ty Γ} (u : Tm (Δ; ty_subst Ty g A))
    : cat_comp (cwf_inst u) (cwf_weaken g A) = cwf_pair M g u.
  Proof.
    apply path_cwf_ext.
    - refine (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_weaken g A) @ assoc _ _ _ @ _).
      exact (ap (fun k => cat_comp k g) (cwf_p_inst u) @ id_left g @ (cwf_p_pair M g u)^).
    - refine (cwf_ext_tm_comp _ _ @ ap (total_tm_fmor M _) (cwf_ext_tm_weaken g A) @ _).
      exact ((cwf_ext_tm_subst _)^ @ cwf_ext_tm_inst u @ (cwf_ext_tm_pair g u)^).
  Qed.

  (** [B[p⁺][⟨id, q⟩] = B]. *)
  Definition cwf_inst_q_weaken_ty {Γ : C} (A : Ty Γ) (B : Ty (cwf_ext M Γ A))
    : ty_subst Ty (cwf_inst (cwf_q M Γ A)) (ty_subst Ty (cwf_weaken (cwf_p M Γ A) A) B) = B
    := (ty_subst_comp Ty _ _ B)^ @ ap (fun u => ty_subst Ty u B) (cwf_inst_q_weaken A)
         @ ty_subst_id Ty B.

End Weaken.

Arguments cwf_inst {_ C} M {Γ A} a : rename.
Arguments cwf_weaken {_ C} M {Γ Δ} s A : rename.

(** * 3. In the families model *)

Section Families.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation M := (fam_cwf U El).

  Example fam_inst {Γ : HSet} (A : Γ -> U) (a : forall γ, El (A γ)) (γ : Γ)
    : cwf_inst M (A := A) a γ = (γ; a γ) := idpath.

  Example fam_weaken {Γ Δ : HSet} (s : Δ -> Γ) (A : Γ -> U) (x : {δ : Δ & El (A (s δ))})
    : cwf_weaken M s A x = (s x.1; x.2) := idpath.

End Families.
