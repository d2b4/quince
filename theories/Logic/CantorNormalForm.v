(** Ordinal notations below ε₀ in Cantor normal form: the terms, their
    order and the normal-form test. A term [cnf_cons a n b] stands for
    ω^a·(n+1)+b. Terms have decidable equality, so they form a set.
    They are compared lexicographically by [cnf_ltb]: first the
    exponents, then the coefficients, then the tails. A term need not
    be in normal form; [cnf_nf] asks that the exponents strictly
    decrease, and [cnf_LT] is the order restricted to normal forms. Its
    laws and its well-foundedness are in [CantorWellFounded].

    Original, following Castéran et al., *Hydras & Co.*, version of 19
    February 2024, chapter 4: the type [T1], p. 75; the comparison and
    [lt], pp. 78-79; [nf_b] and the restriction [LT], pp. 80-81. The
    definitions here are written fresh.

    Contents:
    1. Terms and decidable equality
    2. The order and normal forms

    Layer: Logic.
    Dependencies: HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.

Local Open Scope nat_scope.

(** * 1. Terms and decidable equality *)

(** [cnf_cons a n b] is ω^a·(n+1)+b. *)
Inductive cnf : Type :=
| cnf_zero : cnf
| cnf_cons : cnf -> nat -> cnf -> cnf.

(** The finite ordinal [n+1], and ω. *)
Definition cnf_fin (n : nat) : cnf := cnf_cons cnf_zero n cnf_zero.
Definition cnf_omega : cnf := cnf_cons (cnf_fin 0) 0 cnf_zero.

Definition cnf_exponent (x : cnf) : cnf
  := match x with cnf_zero => cnf_zero | cnf_cons a _ _ => a end.
Definition cnf_coeff (x : cnf) : nat
  := match x with cnf_zero => 0 | cnf_cons _ n _ => n end.
Definition cnf_tail (x : cnf) : cnf
  := match x with cnf_zero => cnf_zero | cnf_cons _ _ b => b end.
Definition cnf_is_cons (x : cnf) : Bool
  := match x with cnf_zero => false | cnf_cons _ _ _ => true end.

Example cnf_tail_omega : cnf_tail (cnf_cons cnf_omega 3 (cnf_fin 2)) = cnf_fin 2
  := idpath.

Definition cnf_zero_ne_cons {a n b} : cnf_zero <> cnf_cons a n b
  := fun p => false_ne_true (ap cnf_is_cons p).

Definition cnf_cons_ne_exponent {a n b a' n' b'} (np : a <> a')
  : cnf_cons a n b <> cnf_cons a' n' b'
  := fun h => np (ap cnf_exponent h).
Definition cnf_cons_ne_coeff {a n b a' n' b'} (nq : n <> n')
  : cnf_cons a n b <> cnf_cons a' n' b'
  := fun h => nq (ap cnf_coeff h).
Definition cnf_cons_ne_tail {a n b a' n' b'} (nr : b <> b')
  : cnf_cons a n b <> cnf_cons a' n' b'
  := fun h => nr (ap cnf_tail h).

Fixpoint decpaths_cnf (x y : cnf) : Decidable (x = y)
  := match x, y with
     | cnf_zero, cnf_zero => inl idpath
     | cnf_zero, cnf_cons _ _ _ => inr cnf_zero_ne_cons
     | cnf_cons _ _ _, cnf_zero => inr (fun p => cnf_zero_ne_cons p^)
     | cnf_cons a n b, cnf_cons a' n' b' =>
         match decpaths_cnf a a', dec_paths n n', decpaths_cnf b b' with
         | inl p, inl q, inl r =>
             inl (ap (fun t => cnf_cons t n b) p
                  @ ap (fun m => cnf_cons a' m b) q @ ap (cnf_cons a' n') r)
         | inr np, _, _ => inr (cnf_cons_ne_exponent np)
         | _, inr nq, _ => inr (cnf_cons_ne_coeff nq)
         | _, _, inr nr => inr (cnf_cons_ne_tail nr)
         end
     end.

Global Instance decidablepaths_cnf : DecidablePaths cnf := decpaths_cnf.

Global Instance ishset_cnf : IsHSet cnf := _.

Example decpaths_cnf_omega_fin
  : (if dec_paths cnf_omega (cnf_fin 0) then true else false) = false
  := idpath.

(** * 2. The order and normal forms *)

(** The lexicographic comparison: exponents, then coefficients, then
    tails. *)
Fixpoint cnf_ltb (x y : cnf) : Bool
  := match x, y with
     | cnf_zero, cnf_zero => false
     | cnf_zero, cnf_cons _ _ _ => true
     | cnf_cons _ _ _, cnf_zero => false
     | cnf_cons a n b, cnf_cons a' n' b' =>
         if cnf_ltb a a' then true
         else if dec_paths a a' then
           (if dec (n < n') then true
            else if dec_paths n n' then cnf_ltb b b' else false)
         else false
     end.

Definition cnf_lt (a b : cnf) : Type := cnf_ltb a b = true.

(** 57 < ω, and ω·4 + 3 < ω^2. *)
Example cnf_lt_fin_omega : cnf_lt (cnf_fin 56) cnf_omega := idpath.
Example cnf_ltb_omega_sq
  : cnf_ltb (cnf_cons (cnf_fin 0) 3 (cnf_fin 2))
      (cnf_cons (cnf_fin 1) 0 cnf_zero) = true
  := idpath.

(** [b] is below ω^a: zero, or its leading exponent is below [a]. *)
Definition cnf_below (b a : cnf) : Bool
  := match b with cnf_zero => true | cnf_cons a' _ _ => cnf_ltb a' a end.

(** Normal form: the exponents strictly decrease, all the way down. *)
Fixpoint cnf_nf (x : cnf) : Bool
  := match x with
     | cnf_zero => true
     | cnf_cons a _ b =>
         if cnf_nf a then (if cnf_nf b then cnf_below b a else false) else false
     end.

(** ω^1·2 + ω^ω·3 is not in normal form; ω^ω + ω^3·5 + 2 is. *)
Example cnf_nf_bad
  : cnf_nf (cnf_cons (cnf_fin 0) 1 (cnf_cons cnf_omega 2 cnf_zero)) = false
  := idpath.
Example cnf_nf_good
  : cnf_nf (cnf_cons cnf_omega 0 (cnf_cons (cnf_fin 2) 4 (cnf_fin 1))) = true
  := idpath.

(** The order restricted to normal forms. *)
Definition cnf_LT (a b : cnf) : Type
  := (cnf_nf a = true) * cnf_lt a b * (cnf_nf b = true).

Example cnf_LT_fin_omega : cnf_LT (cnf_fin 3) cnf_omega
  := (idpath, idpath, idpath).
