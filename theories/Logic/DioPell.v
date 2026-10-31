(** The Pell sequences are Diophantine: the relation [1 < a], [x =
    x_k(a)], [y = y_k(a)] is a [Drel] ([drel_pell]), and so is [1 < a],
    [y = y_k(a)] ([drel_pell_y]). Each condition of [mat_cond] becomes
    a polynomial equation: [x² = d y² + 1] reads [x² + y² = a² y² + 1]
    ([pell_eq_poly]), so [d = a² − 1] needs no subtraction; a
    congruence is two unknowns and one equation ([drel_cong]); [y² ∣
    v] is one unknown ([drel_divides]). [Drel]'s [∨] and [∃] are
    truncated, so the system is restated with truncations ([mat_rel]),
    and since the relation it characterises is a proposition the two
    are equivalent ([mat_rel_iff]). The tactic [dio_rel_with] builds a
    [Drel] from the shape of such a relation, and [drel_pell_at] puts
    [drel_pell] at any four variables, for [Logic/DioPow].

    Original, following the statement of Mathlib's [matiyasevic] in
    [Mathlib/NumberTheory/PellMatiyasevic.lean] (Apache-2.0, at commit
    56a005855ea1), and Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), Definition
    2.1 and Proposition 2.2, pp. 35:6-35:7, for [Drel] and its closure.

    Contents:
    1. Congruence and divisibility
    2. The system with truncations
    3. The Pell relations

    Layer: Logic.
    Dependencies: Logic DioLogic, DioFun, Pell, Matiyasevic;
    Combinatorics NatDivides, NatNormalize, NatCongruence; HoTT
    Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivides NatNormalize NatCongruence.
From Quince.Logic Require Import DioLogic DioFun Pell Matiyasevic.

Local Open Scope nat_scope.

(** * 1. Congruence and divisibility *)

(** [g ≡ h (mod f)]: [∃ i j. g + f·i = h + f·j]. *)
Lemma drel_cong {f g h : (nat -> nat) -> nat} (hf : Dfun f) (hg : Dfun g) (hh : Dfun h)
  : Drel (fun ν => merely (nat_cong (f ν) (g ν) (h ν))).
Proof.
  refine (drel_equiv
    (R := fun ν => hexists (fun i => hexists (fun j => g ν + f ν * i = h ν + f ν * j))) _ _).
  - intro ν. split.
    + intro c. strip_truncations. destruct c as [i [j e]]. exact (tr (i; tr (j; e))).
    + intro c. strip_truncations. destruct c as [i c]. strip_truncations.
      destruct c as [j e]. exact (tr (i; (j; e))).
  - refine (drel_ex (fun i ν => hexists (fun j => g ν + f ν * i = h ν + f ν * j)) _).
    refine (drel_ex (fun j ν => g (fun i => ν (S i)) + f (fun i => ν (S i)) * ν 0
                                = h (fun i => ν (S i)) + f (fun i => ν (S i)) * j) _).
    pose (ρ := fun i => S (S i)).
    exact (drel_feq (dfun_add (dfun_ren ρ hg) (dfun_mul (dfun_ren ρ hf) (dfun_var 1)))
             (dfun_add (dfun_ren ρ hh) (dfun_mul (dfun_ren ρ hf) (dfun_var 0)))).
Defined. (* data: the formula is built *)

(** [f ∣ g]: [∃ c. c·f = g]. *)
Lemma drel_divides {f g : (nat -> nat) -> nat} (hf : Dfun f) (hg : Dfun g)
  : Drel (fun ν => merely (NatDivides (f ν) (g ν))).
Proof.
  refine (drel_equiv (R := fun ν => hexists (fun c => c * f ν = g ν)) _ _).
  - intro ν. exact (idmap, idmap).
  - refine (drel_ex (fun c ν => c * f ν = g ν) _).
    exact (drel_feq (dfun_mul (dfun_var 0) (dfun_ren S hf)) (dfun_ren S hg)).
Defined. (* data: the formula is built *)

(** * 2. The system with truncations *)

(** For [a > 0], [x² = d y² + 1] with [d = a² − 1] is [x² + y² = a² y² + 1]. *)
Lemma pell_eq_poly (a x y : nat) (ha : 0 < a)
  : x * x = pell_d a * y * y + 1 <-> x * x + y * y = a * a * y * y + 1.
Proof.
  destruct a as [|c]; [destruct (not_lt_zero_r _ ha) |].
  rewrite pell_d_succ. split; intro e.
  - rewrite e. nat_norm.
  - apply (isinj_nat_add_r (y * y)). cbn beta. rewrite e. nat_norm.
Qed.

(** [mat_cond] with each [∨] and [∃] truncated, [d] and [d_b] eliminated
    by [pell_eq_poly], and [y² ∣ v], each congruence, truncated. *)
Definition mat_rel (a k x y : nat) : Type
  := prod (1 < a) (prod (k <= y) (hor (prod (x = 1) (y = 0))
       (hexists (fun u => hexists (fun v => hexists (fun s => hexists (fun t =>
        hexists (fun b =>
          prod (x * x + y * y = a * a * y * y + 1)
          (prod (u * u + v * v = a * a * v * v + 1)
          (prod (s * s + t * t = b * b * t * t + 1)
          (prod (1 < b)
          (prod (merely (nat_cong (4 * y) b 1))
          (prod (merely (nat_cong u b a))
          (prod (0 < v)
          (prod (merely (y * y | v))
          (prod (merely (nat_cong u s x))
                (merely (nat_cong (4 * y) t k)))))))))))))))))).

(** At [k = 0] the first alternative holds. *)
Example mat_rel_zero : mat_rel 2 0 1 0 := (_, (_, tr (inl (idpath, idpath)))).

Lemma mat_rel_iff (a k x y : nat)
  : prod (1 < a) (prod (pell_x a k = x) (pell_y a k = y)) <-> mat_rel a k x y.
Proof.
  split.
  - intro h. destruct (fst (matiyasevic_iff a k x y) h) as [ha [hk c]].
    assert (ha' : 0 < a) by exact (leq_trans _ ha).
    refine (ha, (hk, tr _)). destruct c as [c | W]; [exact (inl c) | right].
    destruct W as [u v s t b xy uv st b1 bm1 ba vp yv sx tk].
    refine (tr (u; tr (v; tr (s; tr (t; tr (b; _)))))).
    exact (fst (pell_eq_poly a x y ha') xy, (fst (pell_eq_poly a u v ha') uv,
      (fst (pell_eq_poly b s t (leq_trans _ b1)) st,
      (b1, (tr bm1, (tr ba, (vp, (tr yv, (tr sx, tr tk))))))))).
  - intros [ha [hk c]]. assert (ha' : 0 < a) by exact (leq_trans _ ha).
    strip_truncations. destruct c as [c | w].
    { exact (snd (matiyasevic_iff a k x y) (ha, (hk, inl c))). }
    strip_truncations. destruct w as [u w]. strip_truncations. destruct w as [v w].
    strip_truncations. destruct w as [s w]. strip_truncations. destruct w as [t w].
    strip_truncations. destruct w as [b [xy [uv [st [b1 [bm1 [ba [vp [yv [sx tk]]]]]]]]]].
    strip_truncations. apply (snd (matiyasevic_iff a k x y)). refine (ha, (hk, inr _)).
    exact {| mw_u := u; mw_v := v; mw_s := s; mw_t := t; mw_b := b;
             mw_xy := snd (pell_eq_poly a x y ha') xy;
             mw_uv := snd (pell_eq_poly a u v ha') uv;
             mw_st := snd (pell_eq_poly b s t (leq_trans _ b1)) st;
             mw_b1 := b1; mw_b_one := bm1; mw_b_a := ba; mw_v_pos := vp;
             mw_yv := yv; mw_sx := sx; mw_tk := tk |}.
Qed.

(** * 3. The Pell relations *)

(** A [Dfun] for a polynomial in variables and constants. *)
Ltac dio_fun :=
  first [ exact (dfun_var _) | exact (dfun_cst _)
        | refine (dfun_add _ _); dio_fun | refine (dfun_mul _ _); dio_fun ].

(** A [Drel] for a relation built from [×], [∨], [∃], equations, [<],
    [≤], congruences and divisibility, each over polynomials; [atom] is
    tried first on each part. *)
Ltac dio_rel_with atom :=
  cbv beta;
  first [ atom
        | refine (drel_and _ _); dio_rel_with atom
        | refine (drel_or _ _); dio_rel_with atom
        | lazymatch goal with
          | |- Drel (fun ν => trunctype_type (hexists (@?T ν))) =>
              refine (drel_ex (fun u ν => T ν u) _); dio_rel_with atom
          end
        | refine (drel_cong _ _ _); dio_fun
        | refine (drel_divides _ _); dio_fun
        | refine (drel_lt _ _); dio_fun
        | refine (drel_le _ _); dio_fun
        | refine (drel_feq _ _); dio_fun ].

Ltac dio_rel := dio_rel_with fail.

(** Variables: [a] is [0], [k] is [1], [x] is [2], [y] is [3]. *)
Theorem drel_pell
  : Drel (fun ν => prod (1 < ν 0) (prod (pell_x (ν 0) (ν 1) = ν 2) (pell_y (ν 0) (ν 1) = ν 3))).
Proof.
  refine (drel_equiv (fun ν => mat_rel_iff (ν 0) (ν 1) (ν 2) (ν 3)) _).
  unfold mat_rel. dio_rel.
Defined. (* data: the formula is built *)

(** Variables: [a] is [0], [k] is [1], [y] is [2]; [x = x_k(a)] is
    quantified. *)
Theorem drel_pell_y : Drel (fun ν => prod (1 < ν 0) (pell_y (ν 0) (ν 1) = ν 2)).
Proof.
  refine (drel_equiv (R := fun ν => hexists (fun x =>
    prod (1 < ν 0) (prod (pell_x (ν 0) (ν 1) = x) (pell_y (ν 0) (ν 1) = ν 2)))) _ _).
  - intro ν. split.
    + intros [ha ey]. exact (tr (_; (ha, (idpath, ey)))).
    + intro h. strip_truncations. destruct h as [x [ha [_ ey]]]. exact (ha, ey).
  - refine (drel_ex (fun x ν => prod (1 < ν 0) (prod (pell_x (ν 0) (ν 1) = x)
      (pell_y (ν 0) (ν 1) = ν 2))) _).
    pose (ρ := fun i => match i with 0 => 1 | 1 => 2 | 2 => 0 | i => i end).
    exact (drel_ren ρ drel_pell).
Defined. (* data: the formula is built *)

(** [drel_pell] at any four variables. *)
Definition drel_pell_at (i j l m : nat)
  : Drel (fun ν => prod (1 < ν i) (prod (pell_x (ν i) (ν j) = ν l) (pell_y (ν i) (ν j) = ν m)))
  := drel_ren (fun p => match p with 0 => i | 1 => j | 2 => l | _ => m end) drel_pell.

Example drel_pell_at_formula : (drel_pell_at 0 1 2 3).1 = df_ren
  (fun p => match p with 0 => 0 | 1 => 1 | 2 => 2 | _ => 3 end) drel_pell.1 := idpath.
