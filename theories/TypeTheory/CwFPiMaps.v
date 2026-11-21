(** The terms of a Π-type as maps of contexts. In a category with
    families with a Π-structure, a term of [Π(X, B[σ])] over [Δ], for
    [σ : Δ.X -> Γ.A], is by abstraction a term of [B[σ]] over [Δ.X], so
    a map [g : Δ.X -> Γ.A.B] with [g · p = σ] ([pi_map_lam]). Along
    [w : Δ' -> Δ] it is substituted to [w⁺ · g] ([pi_map_lam_subst]),
    and along a path [X = X'] of types to [e · g], [e : Δ.X' -> Δ.X] the
    comparison of the path ([pi_map_lam_along]). Hence the terms of
    [Π(A, B)[s]] are the maps [Δ.A[s] -> Γ.A.B] over [s⁺]
    ([pi_tm_map]), and a term [c'] of [Π(A, B)[w · s]] is [c[w]] exactly
    when its map is [ŭ · g_c], for [ŭ : Δ'.A[w · s] -> Δ.A[s]] the
    comparison over [w] ([pi_tm_map_subst], [pi_tm_map_subst_inv]). With
    the terms so read, a map of comprehensions [Γ.A.B -> Γ.A'.B'] acts on
    the terms of Π-types by composition, which [CwFPiIso] uses.

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules:
    the glued Π-type needs Π-types to respect isomorphisms of types.

    Contents:
    1. Abstraction of maps over a substitution
    2. The terms of [Π(A, B)[s]] as maps

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTypeCat CwFPi.

Section PiMaps.

  Context `{Funext} {C : PreCategory} (M : CwF C) (P : PiStr M).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT Δ := (total_tm_ob M Δ).

  (** * 1. Abstraction of maps over a substitution *)

  (** Abstraction along a path of the body with its type. *)
  Lemma total_pi_lam {Δ : C} (X : Ty Δ) {Y Y' : Ty (cwf_ext M Δ X)}
    (y : Tm (cwf_ext M Δ X; Y)) (y' : Tm (cwf_ext M Δ X; Y'))
    (e : ((Y; y) : TT (cwf_ext M Δ X)) = (Y'; y'))
    : ((pi_ty P X Y; pi_lam P (B := Y) y) : TT Δ) = (pi_ty P X Y'; pi_lam P (B := Y') y').
  Proof.
    exact (ap (fun z : TT (cwf_ext M Δ X) => ((pi_ty P X z.1; pi_lam P (B := z.1) z.2) : TT Δ)) e).
  Qed.

  (** The comparison [Δ.X' -> Δ.X] of a path [X = X'] of types. *)
  Definition ext_along {Δ : C} {X X' : Ty Δ} (e : X = X') : hom (cwf_ext M Δ X') (cwf_ext M Δ X)
    := transport (fun Y => hom (cwf_ext M Δ Y) (cwf_ext M Δ X)) e (cat_id _).

  Example ext_along_1 {Δ : C} (X : Ty Δ) : ext_along (idpath X) = cat_id _ := idpath.

  Lemma ext_along_p {Δ : C} {X X' : Ty Δ} (e : X = X')
    : cat_comp (ext_along e) (cwf_p M Δ X) = cwf_p M Δ X'.
  Proof. destruct e. exact (id_left _). Qed.

  Lemma ext_along_q {Δ : C} {X X' : Ty Δ} (e : X = X')
    : total_tm_fmor M (ext_along e) (cwf_total_el M Δ X) = cwf_total_el M Δ X'.
  Proof. destruct e. exact (total_tm_fmor_id M _ _). Qed.

  (** [e · e⁻¹ = id] on comprehensions. *)
  Lemma ext_along_pV {Δ : C} {X X' : Ty Δ} (e : X = X')
    : cat_comp (ext_along e) (ext_along e^) = cat_id _.
  Proof. destruct e. exact (id_left _). Qed.

  Context {Γ : C} {A : Ty Γ} (B : Ty (cwf_ext M Γ A)).

  (** [v · g], over [v · σ]. *)
  Definition ext_over_pre {Δ Δ' : C} (v : hom Δ' Δ) {σ : hom Δ (cwf_ext M Γ A)}
    (g : ExtOver M σ B) : ExtOver M (cat_comp v σ) B
    := (cat_comp v g.1; assoc' _ _ _ @ ap (cat_comp v) g.2).

  Example ext_over_pre_mor {Δ Δ' : C} (v : hom Δ' Δ) {σ : hom Δ (cwf_ext M Γ A)}
    (g : ExtOver M σ B) : (ext_over_pre v g).1 = cat_comp v g.1 := idpath.

  (** The term of a map over [σ], with its type, is [q[g]]. *)
  Lemma ext_over_tm_total {Δ : C} {σ : hom Δ (cwf_ext M Γ A)} (g : ExtOver M σ B)
    : ((ty_subst Ty σ B; ext_over_tm M σ B g) : TT Δ) = cwf_ext_tm M g.1.
  Proof. destruct g as [g e]. destruct e. reflexivity. Qed.

  (** [λ] of a map [g : Δ.X -> Γ.A.B] over [σ : Δ.X -> Γ.A]: a term of [Π(X, B[σ])]. *)
  Definition pi_map_lam {Δ : C} (X : Ty Δ) (σ : hom (cwf_ext M Δ X) (cwf_ext M Γ A))
    : ExtOver M σ B <~> Tm (Δ; pi_ty P X (ty_subst Ty σ B))
    := Build_Equiv _ _ _ (pi_lam_equiv M P Δ X _) oE ext_over_tm M σ B.

  Example pi_map_lam_def {Δ : C} (X : Ty Δ) (σ : hom (cwf_ext M Δ X) (cwf_ext M Γ A))
    (g : ExtOver M σ B) : pi_map_lam X σ g = pi_lam P (ext_over_tm M σ B g) := idpath.

  (** Along a path of [σ] and of the maps. *)
  Lemma pi_map_lam_path {Δ : C} (X : Ty Δ) {σ σ' : hom (cwf_ext M Δ X) (cwf_ext M Γ A)}
    (r : σ = σ') (g : ExtOver M σ B) (g' : ExtOver M σ' B) (eg : g.1 = g'.1)
    : ((pi_ty P X (ty_subst Ty σ B); pi_map_lam X σ g) : TT Δ)
      = (pi_ty P X (ty_subst Ty σ' B); pi_map_lam X σ' g').
  Proof. destruct r. exact (ap (fun h => ((pi_ty P X (ty_subst Ty σ B); pi_map_lam X σ h) : TT Δ)) (path_ext_over M g g' eg)). Qed.

  (** [λ(g)[w] = λ(w⁺ · g)]. *)
  Lemma pi_map_lam_subst {Δ Δ' : C} (w : hom Δ' Δ) (X : Ty Δ)
    (σ : hom (cwf_ext M Δ X) (cwf_ext M Γ A)) (g : ExtOver M σ B)
    : total_tm_fmor M w ((pi_ty P X (ty_subst Ty σ B); pi_map_lam X σ g) : TT Δ)
      = (pi_ty P (ty_subst Ty w X) (ty_subst Ty (cat_comp (cwf_weaken M w X) σ) B);
         pi_map_lam (ty_subst Ty w X) _ (ext_over_pre (cwf_weaken M w X) g)).
  Proof.
    refine (path_sigma' (fun B' => Tm (Δ'; B')) (pi_ty_subst M P Δ Δ' w X _)
              (pi_lam_subst M P Δ Δ' w X _ _) @ _).
    apply total_pi_lam.
    refine (ap (total_tm_fmor M (cwf_weaken M w X)) (ext_over_tm_total g) @ _).
    exact ((cwf_ext_tm_comp M _ _)^ @ (ext_over_tm_total (ext_over_pre _ g))^).
  Qed.

  (** Along a path [X = X'], [λ(g) = λ(e · g)]. *)
  Lemma pi_map_lam_along {Δ : C} {X X' : Ty Δ} (e : X = X')
    (σ : hom (cwf_ext M Δ X) (cwf_ext M Γ A)) (g : ExtOver M σ B)
    : ((pi_ty P X (ty_subst Ty σ B); pi_map_lam X σ g) : TT Δ)
      = (pi_ty P X' (ty_subst Ty (cat_comp (ext_along e) σ) B);
         pi_map_lam X' _ (ext_over_pre (ext_along e) g)).
  Proof. destruct e. exact (pi_map_lam_path X (id_left σ)^ g _ (id_left g.1)^). Qed.

  (** * 2. The terms of [Π(A, B)[s]] as maps *)

  (** A term [c] of [Π(A, B)[s]] is the map [g_c : Δ.A[s] -> Γ.A.B] over [s⁺] with
      [λ(g_c) = c], along [Π(A, B)[s] = Π(A[s], B[s⁺])]. *)
  Definition pi_tm_map {Δ : C} (s : hom Δ Γ)
    : Tm (Δ; ty_subst Ty s (pi_ty P A B)) <~> ExtOver M (cwf_weaken M s A) B
    := (pi_map_lam (ty_subst Ty s A) (cwf_weaken M s A))^-1
       oE equiv_transport (fun B' => Tm (Δ; B')) (pi_ty_subst M P Γ Δ s A B).

  Example pi_tm_map_mor {Δ : C} (s : hom Δ Γ) (c : Tm (Δ; ty_subst Ty s (pi_ty P A B)))
    : (pi_tm_map s c).1
      = cwf_pair M (cwf_weaken M s A)
          (pi_unlam M P (transport (fun B' => Tm (Δ; B')) (pi_ty_subst M P Γ Δ s A B) c))
    := idpath.

  Lemma pi_tm_map_total {Δ : C} (s : hom Δ Γ) (c : Tm (Δ; ty_subst Ty s (pi_ty P A B)))
    : ((ty_subst Ty s (pi_ty P A B); c) : TT Δ)
      = (pi_ty P (ty_subst Ty s A) (ty_subst Ty (cwf_weaken M s A) B);
         pi_map_lam _ _ (pi_tm_map s c)).
  Proof.
    refine (path_sigma' (fun B' => Tm (Δ; B')) (pi_ty_subst M P Γ Δ s A B) idpath @ _).
    exact (ap (fun t => ((_; t) : TT Δ)) (eisretr (pi_map_lam _ _) _)^).
  Qed.

  Section Restrict.

    Context {Δ Δ' : C} (w : hom Δ' Δ) (s : hom Δ Γ).

    (** The comparison [ŭ : Δ'.A[w · s] -> Δ.A[s]] over [w]. *)
    Definition pi_restr : hom (cwf_ext M Δ' (ty_subst Ty (cat_comp w s) A))
                            (cwf_ext M Δ (ty_subst Ty s A))
      := cat_comp (ext_along (ty_subst_comp Ty w s A)^) (cwf_weaken M w (ty_subst Ty s A)).

    Example pi_restr_mor
      : pi_restr
        = cat_comp (ext_along (ty_subst_comp Ty w s A)^) (cwf_weaken M w (ty_subst Ty s A))
      := idpath.

    Lemma pi_restr_p
      : cat_comp pi_restr (cwf_p M Δ (ty_subst Ty s A))
        = cat_comp (cwf_p M Δ' (ty_subst Ty (cat_comp w s) A)) w.
    Proof.
      refine (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_weaken M w _) @ assoc _ _ _ @ _).
      exact (ap (fun v => cat_comp v w) (ext_along_p _)).
    Qed.

    (** [ŭ · s⁺ = (w · s)⁺]. *)
    Lemma pi_restr_weaken
      : cat_comp pi_restr (cwf_weaken M s A) = cwf_weaken M (cat_comp w s) A.
    Proof.
      apply path_cwf_ext.
      - refine (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_weaken M s A) @ assoc _ _ _ @ _).
        refine (ap (fun v => cat_comp v s) pi_restr_p @ assoc' _ _ _ @ _).
        exact (cwf_p_weaken M _ A)^.
      - refine (cwf_ext_tm_comp M _ _ @ ap (total_tm_fmor M _) (cwf_ext_tm_weaken M s A) @ _).
        refine (total_tm_fmor_comp M _ _ _ @ _).
        refine (ap (total_tm_fmor M _) ((cwf_ext_tm_subst M _)^ @ cwf_ext_tm_weaken M w _) @ _).
        exact (ext_along_q _ @ (cwf_ext_tm_weaken M _ A)^).
    Qed.

    (** [ŭ · g], over [(w · s)⁺]. *)
    Definition ext_over_restr (g : ExtOver M (cwf_weaken M s A) B)
      : ExtOver M (cwf_weaken M (cat_comp w s) A) B
      := (cat_comp pi_restr g.1; assoc' _ _ _ @ ap (cat_comp pi_restr) g.2 @ pi_restr_weaken).

    Example ext_over_restr_mor (g : ExtOver M (cwf_weaken M s A) B)
      : (ext_over_restr g).1 = cat_comp pi_restr g.1 := idpath.

    (** [c'] is [c[w]], with their types, exactly when [g_{c'} = ŭ · g_c]. *)
    Theorem pi_tm_map_subst (c : Tm (Δ; ty_subst Ty s (pi_ty P A B)))
      (c' : Tm (Δ'; ty_subst Ty (cat_comp w s) (pi_ty P A B)))
      (ea : ((ty_subst Ty (cat_comp w s) (pi_ty P A B); c') : TT Δ')
            = total_tm_fmor M w (ty_subst Ty s (pi_ty P A B); c))
      : pi_tm_map (cat_comp w s) c' = ext_over_restr (pi_tm_map s c).
    Proof.
      apply (equiv_inj (pi_map_lam _ _)).
      refine (total_path_transport M idpath _ _ _).
      refine ((pi_tm_map_total _ c')^ @ ea @ ap (total_tm_fmor M w) (pi_tm_map_total s c) @ _).
      refine (pi_map_lam_subst w _ _ _ @ pi_map_lam_along (ty_subst_comp Ty w s A)^ _ _ @ _).
      refine (pi_map_lam_path _ (assoc _ _ _ @ pi_restr_weaken) _ _ (assoc _ _ _)).
    Qed.

    Theorem pi_tm_map_subst_inv (c : Tm (Δ; ty_subst Ty s (pi_ty P A B)))
      (c' : Tm (Δ'; ty_subst Ty (cat_comp w s) (pi_ty P A B)))
      (h : pi_tm_map (cat_comp w s) c' = ext_over_restr (pi_tm_map s c))
      : ((ty_subst Ty (cat_comp w s) (pi_ty P A B); c') : TT Δ')
        = total_tm_fmor M w (ty_subst Ty s (pi_ty P A B); c).
    Proof.
      pose (c'' := transport (fun B' => Tm (Δ'; B')) (ty_subst_comp Ty w s (pi_ty P A B))^
                     (tm_subst Ty Tm w c)).
      pose proof (total_transport M (ty_subst_comp Ty w s (pi_ty P A B)) (tm_subst Ty Tm w c))
        as e''.
      refine (_ @ e'').
      refine (ap (fun t => ((_; t) : TT Δ')) _).
      apply (equiv_inj (pi_tm_map (cat_comp w s))).
      exact (h @ (pi_tm_map_subst c c'' e'')^).
    Qed.

  End Restrict.

End PiMaps.
