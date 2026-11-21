(** Maps of terms of Π-types read along a weakening. In a category with
    families with a Π-structure, for [v : Δ -> Γ], [A] over [Γ] and [B]
    over [Γ.A], a term of [Π(A, B)[v][s]] over [W] is read both in
    [Π(A[v], B[v⁺])[s]], as a map [g : W.A[v][s] -> Δ.A[v].B[v⁺]], and in
    [Π(A, B)[s · v]], as a map [g' : W.A[s · v] -> Γ.A.B]
    ([CwFPiMaps.pi_tm_map]); then [g · v⁺⁺ = e · g'] for the comparison
    [e : W.A[v][s] -> W.A[s · v]] ([pi_tm_map_wk]). The abstraction of
    [g · v⁺⁺] is that of [g] ([pi_map_lam_wk]). Also: two composites of
    weakenings over the same map agree along the path of their types
    ([weaken_comp_swap]).

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules:
    the comparison of Π-types under substitution ([CwFPseudoPiCmp])
    reads terms this way.

    Contents:
    1. Weakenings along paths of types
    2. A term of [Π(A, B)[v][s]] read at [v] and at [s · v]

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTypeCat CwFTySubst
  CwFTySubstLaws CwFPi CwFPiMaps CwFPseudoSigmaTm CwFTyPaths.

(** * 1. Weakenings along paths of types *)

Section Generic.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation tymor Γ e := (iso_mor (idtoiso (C := ty_precategory M Γ) e)).

  (** [ext_along e⁻¹] is the map of the isomorphism of [e]. *)
  Lemma ext_along_inv_tymor {Δ : C} {X X' : Ty Δ} (e : X = X')
    : ext_along M e^ = (tymor Δ e).1.
  Proof. destruct e. reflexivity. Qed.

  Lemma ext_along_sect {Δ : C} {X X' : Ty Δ} (e : X = X')
    : cat_comp (ext_along M e) (ext_along M e^) = cat_id _.
  Proof. destruct e. exact (id_left _). Qed.

  (** Two composites of weakenings over the same map agree along the path of their types. *)
  Lemma weaken_comp_swap {Θ Ξ Ξ' Ω : C} (u : hom Θ Ξ) (v : hom Ξ Ω) (u' : hom Θ Ξ')
    (v' : hom Ξ' Ω) (Y : Ty Ω) (r : cat_comp u v = cat_comp u' v')
    (e : ty_subst Ty u (ty_subst Ty v Y) = ty_subst Ty u' (ty_subst Ty v' Y))
    : cat_comp (tymor Θ e).1 (cat_comp (cwf_weaken M u' _) (cwf_weaken M v' Y))
      = cat_comp (cwf_weaken M u _) (cwf_weaken M v Y).
  Proof.
    pose proof (weaken_comp_tymor M u v _ Y idpath (ty_subst_comp Ty u v Y)) as wa.
    pose proof (weaken_comp_tymor M u' v' _ Y r^
                  (ap (fun x => ty_subst Ty x Y) r @ ty_subst_comp Ty u' v' Y)) as wb.
    assert (k : e = (ty_subst_comp Ty u v Y)^ @ (ap (fun x => ty_subst Ty x Y) r
                                                   @ ty_subst_comp Ty u' v' Y))
      by apply path_ishprop.
    rewrite k, <- (tymor_pp M), (ty_comp_mor M), assoc', wb, <- wa, assoc, <- (ty_comp_mor M), (tymor_pp M), concat_Vp.
    exact (id_left _).
  Qed.

End Generic.

(** * 2. A term of [Π(A, B)[v][s]] read at [v] and at [s · v] *)

Section PiWk.

  Context `{Funext} {C : PreCategory} (M : CwF C) (Q : PiStr M).

  Local Notation Ty := (cwf_ty M).

  Context {Γ Δ : C} (v : hom Δ Γ) {A : Ty Γ} (B : Ty (cwf_ext M Γ A)).

  Local Notation vp := (cwf_weaken M v A).
  Local Notation vpp := (cwf_weaken M vp B).

  (** [g · v⁺⁺], over [σ · v⁺]. *)
  Definition ext_over_wk {W : C} {σ : hom W (cwf_ext M Δ (ty_subst Ty v A))}
    (g : ExtOver M σ (ty_subst Ty vp B)) : ExtOver M (cat_comp σ vp) B
    := (cat_comp g.1 vpp; assoc' _ _ _ @ ap (cat_comp g.1) (cwf_p_weaken M vp B) @ assoc _ _ _
                          @ ap (fun w => cat_comp w vp) g.2).

  Example ext_over_wk_mor {W : C} {σ : hom W (cwf_ext M Δ (ty_subst Ty v A))}
    (g : ExtOver M σ (ty_subst Ty vp B)) : (ext_over_wk g).1 = cat_comp g.1 vpp
    := idpath.

  (** [λ(g · v⁺⁺) = λ(g)], with their types. *)
  Lemma pi_map_lam_wk {W : C} (X : Ty W) (σ : hom (cwf_ext M W X) (cwf_ext M Δ (ty_subst Ty v A)))
    (g : ExtOver M σ (ty_subst Ty vp B))
    : ((pi_ty Q X (ty_subst Ty (cat_comp σ vp) B); pi_map_lam M Q B X _ (ext_over_wk g))
       : total_tm_ob M W)
      = (pi_ty Q X (ty_subst Ty σ (ty_subst Ty vp B)); pi_map_lam M Q (ty_subst Ty vp B) X σ g).
  Proof.
    apply total_pi_lam.
    exact (ext_over_tm_total M B (ext_over_wk g) @ cwf_ext_tm_weaken_comp M vp B g.1
           @ (ext_over_tm_total M _ g)^).
  Qed.

  (** The map of a term of [Π(A[v], B[v⁺])[s]], followed by [v⁺⁺], is the map of the same
      term read in [Π(A, B)[s · v]], after [W.A[v][s] -> W.A[s · v]]. *)
  Theorem pi_tm_map_wk {W : C} (s : hom W Δ)
    (t' : cwf_tm M (W; ty_subst Ty s (ty_subst Ty v (pi_ty Q A B))))
    : cat_comp (pi_tm_map M Q (ty_subst Ty vp B) s
                  (tm_along M W (ty_subst_hom M s (iso_mor (idtoiso (C := ty_precategory M Δ)
                                                              (pi_ty_subst M Q Γ Δ v A B)))) t')).1
        vpp
      = cat_comp (ext_along M (ty_subst_comp Ty s v A))
          (pi_tm_map M Q B (cat_comp s v)
             (transport (fun T => cwf_tm M (W; T)) (ty_subst_comp Ty s v (pi_ty Q A B))^ t')).1.
  Proof.
    set (c := tm_along M W _ t').
    set (t := transport (fun T => cwf_tm M (W; T)) _ t').
    set (g := pi_tm_map M Q (ty_subst Ty vp B) s c).
    pose proof (ap (fun w => cat_comp w (cat_comp (cwf_weaken M s (ty_subst Ty v A)) vp))
                  (ext_along_inv_tymor M (ty_subst_comp Ty s v A))
                @ weaken_comp_tymor M s v _ A idpath (ty_subst_comp Ty s v A)) as r.
    set (g' := ext_over_pre M B (ext_along M (ty_subst_comp Ty s v A)^) (ext_over_wk g)).
    set (G := (g'.1; g'.2 @ r) : ExtOver M (cwf_weaken M (cat_comp s v) A) B).
    assert (eG : pi_tm_map M Q B (cat_comp s v) t = G).
    { apply (equiv_inj (pi_map_lam M Q B _ _)).
      apply (total_path_transport M idpath).
      refine ((pi_tm_map_total M Q B _ t)^ @ total_transport M _ t' @ _).
      refine ((tm_along_idtoiso_total M _ t')^ @ _).
      rewrite <- (ty_subst_hom_tymor M).
      refine (pi_tm_map_total M Q _ s c @ (pi_map_lam_wk _ _ g)^ @ _).
      refine (pi_map_lam_along M Q B (ty_subst_comp Ty s v A)^ _ _ @ _).
      exact (pi_map_lam_path M Q B _ r g' G idpath). }
    refine (_ @ ap (fun h => cat_comp _ h.1) eG^).
    cbn. rewrite assoc, (ext_along_sect M). exact (id_left _)^.
  Qed.

End PiWk.
