(** The reduction lemma for [PA_ω] ([Logic/PAOmega]): derivations of
    [¬C, Γ] at height [α] and of [C, Γ] at height [β], for [C] of rank
    at most the cut bound [ρ], merge into one of [Γ] at height
    [α + β] with no cut of rank [ρ] or more ([pw_reduce_pos], for [C]
    a disjunction, an existential or a literal). By induction on the
    second derivation: a rule whose main formula is [C] becomes a cut
    on a subformula of [C], of rank below [ρ], against an inversion of
    the first derivation ([Logic/PAOmegaInversion]); a true literal [C]
    makes [¬C] false, and inversion drops it. Every other rule is kept,
    its heights moved up by [α]. Either [C] or [¬C] is of the first
    kind, so [pw_reduce] removes any such cut, at a height bounding
    both [α + β] and [β + α]. It is the step of cut elimination that
    lowers the cut bound.

    Original, after Bryce and Goré, "A formally verified constructive
    proof of the consistency of Peano arithmetic using ordinal
    assignments", arXiv 2603.00487v1 (2026), the cut cases in the
    proof of Theorem 13, section 3.3, pp. 28-31 (atomic and
    disjunctive cut formulas, p. 30). They reduce each cut inside
    their cut elimination at exact heights; here the reduction is a
    separate lemma at the bound [α + β].

    Contents:
    1. Formulas whose rules are not inverted
    2. The reduction lemma

    Layer: Logic.
    Dependencies: ArithNnf, CantorNormalForm, CantorWellFounded,
    CantorArith, PAOmega, PAOmegaInversion, Syntax, NaturalDeduction,
    Robinson, RobinsonLeibniz; Hierarchy List; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Logic Require Import Syntax NaturalDeduction Robinson RobinsonLeibniz.
From Quince.Logic Require Import CantorNormalForm CantorWellFounded CantorArith.
From Quince.Logic Require Import ArithNnf PAOmega PAOmegaInversion.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Formulas whose rules are not inverted *)

(** Disjunctions, existentials and literals: the formulas whose rules
    are not inverted. Of a formula and its negation, one is of this
    kind. *)
Definition npos {n : nat} (C : nform n) : Type
  := match C with @nand _ _ _ | @nall _ _ => Empty | _ => Unit end.

Example npos_example : npos (nneg (nall (nlit true v0 v0)) : nform 0) := tt.

Definition npos_or_neg {n : nat} (C : nform n) : npos C + npos (nneg C)
  := match C as C' return npos C' + npos (nneg C') with
     | @nand _ _ _ | @nall _ _ => inr tt
     | _ => inl tt
     end.

Lemma cnf_lt_self_add {α β β' : cnf} : cnf_lt β' β -> cnf_lt α (cnf_add α β).
Proof.
  intros l.
  refine (transport (fun x => cnf_lt x _) (cnf_add_zero_r α) (cnf_lt_add_r α cnf_zero β _)).
  destruct β as [|a n b]; [destruct (cnf_lt_zero _ l)|reflexivity].
Qed.

(** * 2. The reduction lemma *)

Lemma pw_reduce_pos {ρ : nat} {C : nform 0} (pos : npos C) (r : nrank C <= ρ) {α : cnf}
  {β : cnf} {Δ : list (nform 0)} (d : pw ρ β Δ)
  : forall Γ, pw ρ α (nneg C :: Γ) -> seq_within (fun D => D = C) Δ Γ
    -> pw ρ (cnf_add α β) Γ.
Proof.
  induction d as [β Δ b s t i hl|β Δ A B β1 γ1 i l d1 IH1 l' d2 IH2|β Δ A B β1 i l d IH|β Δ A B β1 i l d IH|β Δ A β1 i l d IH|β Δ A k β1 i l d IH|β Δ C' β1 γ1 r' l d1 IH1 l' d2 IH2];
    intros Γ e h.
  all: try (destruct (h _ i) as [p|j]; [try exact (Empty_rec (transport npos p^ pos))|]).
  - destruct p.
    refine (pw_raise (cnf_le_add_r α _) (pw_inv_false _ e)).
    exact (nlit_true_negb b s t hl).
  - exact (pw_lit b s t j hl).
  - exact (pw_and A B _ _ j
             (cnf_lt_add_r α _ _ l)
             (IH1 _ (pw_weaken e (seq_incl_cons _ (seq_incl_tl _ _))) (seq_within_cons idpath h))
             (cnf_lt_add_r α _ _ l')
             (IH2 _ (pw_weaken e (seq_incl_cons _ (seq_incl_tl _ _))) (seq_within_cons idpath h))).
  - destruct p.
    exact (pw_cut A _ _ (leq_trans (leq_succ (leq_nat_max_l _ _)) r)
             (cnf_lt_add_r α _ _ l)
             (IH _ (pw_weaken e (seq_incl_cons _ (seq_incl_tl _ _))) (seq_within_cons idpath h))
             (cnf_lt_self_add l) (pw_inv_andl e)).
  - exact (pw_orl A B _ j (cnf_lt_add_r α _ _ l)
             (IH _ (pw_weaken e (seq_incl_cons _ (seq_incl_tl _ _))) (seq_within_cons idpath h))).
  - destruct p.
    exact (pw_cut B _ _ (leq_trans (leq_succ (leq_nat_max_r _ _)) r)
             (cnf_lt_add_r α _ _ l)
             (IH _ (pw_weaken e (seq_incl_cons _ (seq_incl_tl _ _))) (seq_within_cons idpath h))
             (cnf_lt_self_add l) (pw_inv_andr e)).
  - exact (pw_orr A B _ j (cnf_lt_add_r α _ _ l)
             (IH _ (pw_weaken e (seq_incl_cons _ (seq_incl_tl _ _))) (seq_within_cons idpath h))).
  - exact (pw_all A _ j (fun k => cnf_lt_add_r α _ _ (l k))
             (fun k => IH k _ (pw_weaken e (seq_incl_cons _ (seq_incl_tl _ _)))
                         (seq_within_cons idpath h))).
  - destruct p.
    exact (pw_cut (ninst A k) _ _ (transport (fun n => S n <= ρ) (nrank_ninst A k)^ r)
             (cnf_lt_add_r α _ _ l)
             (IH _ (pw_weaken e (seq_incl_cons _ (seq_incl_tl _ _))) (seq_within_cons idpath h))
             (cnf_lt_self_add l)
             (transport (fun F => pw ρ α (F :: Γ)) (ninst_nneg A k) (pw_inv_all k e))).
  - exact (pw_ex A k _ j (cnf_lt_add_r α _ _ l)
             (IH _ (pw_weaken e (seq_incl_cons _ (seq_incl_tl _ _))) (seq_within_cons idpath h))).
  - exact (pw_cut C' _ _ r' (cnf_lt_add_r α _ _ l)
             (IH1 _ (pw_weaken e (seq_incl_cons _ (seq_incl_tl _ _))) (seq_within_cons idpath h))
             (cnf_lt_add_r α _ _ l')
             (IH2 _ (pw_weaken e (seq_incl_cons _ (seq_incl_tl _ _))) (seq_within_cons idpath h))).
Qed.

(** The reduction lemma: a cut on [C] of rank at most the cut bound,
    removed at any height bounding both sums. *)
Lemma pw_reduce {ρ : nat} {α β δ : cnf} {Γ : list (nform 0)} (C : nform 0)
  : nrank C <= ρ -> pw ρ α (C :: Γ) -> pw ρ β (nneg C :: Γ)
    -> cnf_le (cnf_add α β) δ -> cnf_le (cnf_add β α) δ -> pw ρ δ Γ.
Proof.
  intros r d1 d2 e1 e2.
  destruct (npos_or_neg C) as [p|p].
  - exact (pw_raise e2 (pw_reduce_pos p r d1 Γ d2 (seq_within_head Γ idpath))).
  - refine (pw_raise e1 (pw_reduce_pos p _ d2 Γ _ (seq_within_head Γ idpath))).
    + exact (transport (fun n => n <= ρ) (nrank_nneg C)^ r).
    + exact (transport (fun F => pw ρ α (F :: Γ)) (nneg_nneg C)^ d1).
Qed.
