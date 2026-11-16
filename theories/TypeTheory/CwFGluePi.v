(** The Π-structure on the glued cwf. For a pseudo cwf-morphism
    [Q : N -> M] preserving Π-types stably up to isomorphism
    ([PseudoPreservesPiStable]), the glued Π-type ([CwFGluePiTy]),
    stable under substitution ([CwFGluePiSubst]), with the glued
    abstraction, an equivalence ([CwFGluePiLam]), is a Π-structure on
    [Gl(Q)] ([glue_pi]): abstraction is stable under substitution,
    [(λt)[m] = λ(t[m⁺])] ([glue_pi_lam_subst]), as its parts in [M] and
    in [N] are ([glue_pi_lam_subst_m], [glue_pi_lam_subst_n]). Both
    projections [Gl(Q) -> M] and [Gl(Q) -> N] preserve it on the nose
    ([glue_pr_m_preserves_pi], [glue_pr_n_preserves_pi]).

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules.

    Contents:
    1. Abstractions with their types
    2. Glued abstraction under substitution
    3. The Π-structure on Gl(Q)

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso Comma.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTypeCat CwFPseudoMor
  CwFPi CwFMorPi CwFTransport CwFPseudoPreserves CwFPseudoPiStable CwFGlueTy CwFGlueTm
  CwFGlueLift CwFGlueExt CwFGlue CwFGlueId CwFGlueSigmaSubst CwFGlueSigma CwFGluePiTy
  CwFGluePiSubst CwFGluePiLam.

(** * 1. Abstractions with their types *)

(** [(Π(A, B); λb) = (Π(A, B'); λb')] when [(B; b) = (B'; b')]. *)
Lemma pi_lam_total `{Funext} {C : PreCategory} (M : CwF C) (Q : PiStr M) {Γ : C}
  {A : cwf_ty M Γ} {B B' : cwf_ty M (cwf_ext M Γ A)} (b : cwf_tm M (cwf_ext M Γ A; B))
  (b' : cwf_tm M (cwf_ext M Γ A; B'))
  (e : ((B; b) : total_tm_ob M (cwf_ext M Γ A)) = (B'; b'))
  : ((pi_ty Q A B; pi_lam Q b) : total_tm_ob M Γ) = (pi_ty Q A B'; pi_lam Q b').
Proof.
  exact (ap (fun w : total_tm_ob M (cwf_ext M Γ A) =>
               ((pi_ty Q A w.1; pi_lam Q w.2) : total_tm_ob M Γ)) e).
Qed.

Section GluePi.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M)
    (QN : PiStr N) (QM : PiStr M) (h : PseudoPreservesPi P QN QM).

  Local Notation G := (cwf_glue P).
  Local Notation TyG := (cwf_ty (cwf_glue P)).
  Local Notation TmG := (cwf_tm (cwf_glue P)).
  Local Notation TyM := (cwf_ty M).
  Local Notation TmM := (cwf_tm M).
  Local Notation TyN := (cwf_ty N).
  Local Notation TmN := (cwf_tm N).
  Local Notation GTm x z := (cwf_tm (cwf_glue P) (x; z)).

  (** * 2. Glued abstraction under substitution *)

  (** The parts of [(λt)[m]] are those of [λ(t[m⁺])], along any path
      [Π(z, z₂)[m] = Π(z[m], z₂[m⁺])], such as [glue_pi_ty_subst]: types form a set. *)
  Lemma glue_pi_lam_subst_m {x y : glue_ctx P} (m : hom y x) (z : GlueTy P x)
    (z₂ : GlueTy P (cwf_glue_ext P x z)) (t : GTm (cwf_glue_ext P x z) z₂)
    (e : ty_subst TyG m (glue_pi_ty P QN QM h z z₂)
           = glue_pi_ty P QN QM h (ty_subst TyG m z) (ty_subst TyG (cwf_weaken G m z) z₂))
    : glue_tm_m P (transport (fun w => GTm y w) e (tm_subst TyG TmG m (glue_pi_lam P QN QM h z z₂ t)))
      = glue_tm_m P (glue_pi_lam P QN QM h _ _ (tm_subst TyG TmG (cwf_weaken G m z) t)).
  Proof.
    apply (total_path_transport M idpath).
    refine (glue_tm_m_transport P e _ @ _).
    refine (ap (exist (fun T => TmM (y.1; T)) _)
              (glue_tm_m_subst P m _ (glue_pi_lam P QN QM h z z₂ t)) @ _).
    refine ((total_transport_fwd M (pi_ty_subst _ QM _ _ (fst m.1) z.1 z₂.1) _)^ @ _).
    refine (ap (exist (fun T => TmM (y.1; T)) _) (pi_lam_subst _ QM _ _ (fst m.1) z.1 z₂.1 _)
            @ _).
    apply (pi_lam_total M QM).
    refine (_ @ ap (exist (fun T => TmM (_; T)) _) (glue_tm_m_subst P (cwf_weaken G m z) z₂ t)^).
    exact (ap (fun s => ((ty_subst TyM s z₂.1; tm_subst TyM TmM s (glue_tm_m P t))
                         : total_tm_ob M _))
             (glue_weaken_m P m z)^).
  Qed.

  Lemma glue_pi_lam_subst_n {x y : glue_ctx P} (m : hom y x) (z : GlueTy P x)
    (z₂ : GlueTy P (cwf_glue_ext P x z)) (t : GTm (cwf_glue_ext P x z) z₂)
    (e : ty_subst TyG m (glue_pi_ty P QN QM h z z₂)
           = glue_pi_ty P QN QM h (ty_subst TyG m z) (ty_subst TyG (cwf_weaken G m z) z₂))
    : glue_tm_n P (transport (fun w => GTm y w) e (tm_subst TyG TmG m (glue_pi_lam P QN QM h z z₂ t)))
      = glue_tm_n P (glue_pi_lam P QN QM h _ _ (tm_subst TyG TmG (cwf_weaken G m z) t)).
  Proof.
    apply (total_path_transport N idpath).
    refine (glue_tm_n_transport P e _ @ _).
    refine (ap (exist (fun T => TmN (y.2.1; T)) _)
              (glue_tm_n_subst P m _ (glue_pi_lam P QN QM h z z₂ t)) @ _).
    refine ((total_transport_fwd N (pi_ty_subst _ QN _ _ (snd m.1) z.2.1 z₂.2.1) _)^ @ _).
    refine (ap (exist (fun T => TmN (y.2.1; T)) _)
              (pi_lam_subst _ QN _ _ (snd m.1) z.2.1 z₂.2.1 _) @ _).
    apply (pi_lam_total N QN).
    refine (_ @ ap (exist (fun T => TmN (_; T)) _) (glue_tm_n_subst P (cwf_weaken G m z) z₂ t)^).
    exact (ap (fun s => ((ty_subst TyN s z₂.2.1; tm_subst TyN TmN s (glue_tm_n P t))
                         : total_tm_ob N _))
             (glue_weaken_n P m z)^).
  Qed.

  (** [(λt)[m] = λ(t[m⁺])]. *)
  Theorem glue_pi_lam_subst {x y : glue_ctx P} (m : hom y x) (z : GlueTy P x)
    (z₂ : GlueTy P (cwf_glue_ext P x z)) (t : GTm (cwf_glue_ext P x z) z₂)
    (e : ty_subst TyG m (glue_pi_ty P QN QM h z z₂)
           = glue_pi_ty P QN QM h (ty_subst TyG m z) (ty_subst TyG (cwf_weaken G m z) z₂))
    : transport (fun w => GTm y w) e (tm_subst TyG TmG m (glue_pi_lam P QN QM h z z₂ t))
      = glue_pi_lam P QN QM h _ _ (tm_subst TyG TmG (cwf_weaken G m z) t).
  Proof. exact (path_glue_tm_mn P _ _ (glue_pi_lam_subst_m m z z₂ t e) (glue_pi_lam_subst_n m z z₂ t e)). Qed.

End GluePi.

(** * 3. The Π-structure on Gl(Q) *)

Section Structure.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M)
    (QN : PiStr N) (QM : PiStr M) (h : PseudoPreservesPi P QN QM)
    (hs : PseudoPreservesPiStable h).

  Definition glue_pi : PiStr (cwf_glue P)
    := @Build_PiStr _ _ (cwf_glue P) (fun x z z₂ => glue_pi_ty P QN QM h z z₂)
         (fun x z z₂ => glue_pi_lam P QN QM h z z₂)
         (fun x z z₂ => isequiv_glue_pi_lam P QN QM h z z₂)
         (fun x y m z z₂ => glue_pi_ty_subst P QN QM h hs m z z₂)
         (fun x y m z z₂ t => glue_pi_lam_subst P QN QM h m z z₂ t _).

  Example glue_pi_ty_def {x : glue_ctx P} (z : GlueTy P x) (z₂ : GlueTy P (cwf_glue_ext P x z))
    : pi_ty glue_pi z z₂ = glue_pi_ty P QN QM h z z₂ := idpath.

  (** Both projections send [Π(z, z₂)] and [λt] to their parts, on the nose. *)

  Definition glue_pr_m_preserves_pi : PreservesPi (cwf_glue_pr_m P) glue_pi QM
    := @Build_PreservesPi _ _ _ _ _ (cwf_glue_pr_m P) glue_pi QM
         (fun x z z₂ => idpath) (fun x z z₂ t => idpath).

  Definition glue_pr_n_preserves_pi : PreservesPi (cwf_glue_pr_n P) glue_pi QN
    := @Build_PreservesPi _ _ _ _ _ (cwf_glue_pr_n P) glue_pi QN
         (fun x z z₂ => idpath) (fun x z z₂ t => idpath).

  Example glue_pr_m_preserves_pi_ty {x : glue_ctx P} (z : GlueTy P x)
    (z₂ : GlueTy P (cwf_glue_ext P x z))
    : pres_pi_ty glue_pr_m_preserves_pi x z z₂ = idpath := idpath.

  Example glue_pr_n_preserves_pi_lam {x : glue_ctx P} (z : GlueTy P x)
    (z₂ : GlueTy P (cwf_glue_ext P x z)) (t : cwf_tm (cwf_glue P) (cwf_glue_ext P x z; z₂))
    : pres_pi_lam glue_pr_n_preserves_pi x z z₂ t = idpath := idpath.

End Structure.
