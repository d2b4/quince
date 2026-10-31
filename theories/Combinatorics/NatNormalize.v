(** A normaliser for commutative-semiring identities over ℕ. An
    expression ([nexpr]) is built from variables, constants, [+] and
    [×]; its polynomial ([nx_poly]) is a list of monomials, each a
    list of variables, a constant [k] being [k] empty monomials. Sorting
    each monomial and then the list ([nx_norm]) keeps the value
    ([nx_norm_den]), so expressions with equal normal forms are equal
    ([nx_norm_sound]). The tactic [nat_norm] proves a goal [a = b] in
    [nat] this way: it collects the atoms of [a] and [b] (the subterms
    that are not [+], [×], [0] or [S]), quotes both sides, and checks
    that the normal forms agree by computation.

    Two polynomials over ℕ are equal exactly when they have the same
    monomials with the same multiplicities, and sorting by a total
    order makes those lists equal; so [nat_norm] proves every identity
    of commutative semirings, though constants are unary and large
    ones are slow.

    Original: the textbook normalisation of commutative-semiring terms
    by sorted lists of monomials. It exists because [Logic/] may use
    neither Stdlib's [ring] nor Coq-HoTT's [Classes] tactics, and
    [Algebra/CRingNormal]'s [cring_paths], built the same way on
    [Numbers/Monomial], needs negatives and sits in layers that
    [Combinatorics/] and [Logic/] cannot import.

    Contents:
    1. Expressions
    2. Polynomials as lists of monomials
    3. Sorting
    4. The tactic [nat_norm]

    Layer: Combinatorics.
    Dependencies: Hierarchy List; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Expressions *)

Inductive nexpr : Type :=
| nx_var : nat -> nexpr
| nx_cst : nat -> nexpr
| nx_add : nexpr -> nexpr -> nexpr
| nx_mul : nexpr -> nexpr -> nexpr.

Fixpoint nx_den (ρ : nat -> nat) (e : nexpr) : nat
  := match e with
     | nx_var i => ρ i
     | nx_cst k => k
     | nx_add a b => nx_den ρ a + nx_den ρ b
     | nx_mul a b => nx_den ρ a * nx_den ρ b
     end.

Example nx_den_square : nx_den (fun i => i + 2) (nx_mul (nx_var 1) (nx_var 1)) = 9 := idpath.

(** The value of variable [i] is the [i]-th atom, [0] past the end. *)
Fixpoint nx_env (l : list nat) (i : nat) : nat
  := match l, i with
     | nil, _ => 0
     | x :: _, 0 => x
     | _ :: l, S i => nx_env l i
     end.

Example nx_env_two : (nx_env [4, 5] 1, nx_env [4, 5] 2) = (5, 0) := idpath.

(** * 2. Polynomials as lists of monomials *)

Fixpoint nxm_den (ρ : nat -> nat) (m : list nat) : nat
  := match m with nil => 1 | i :: m => ρ i * nxm_den ρ m end.

Fixpoint nxp_den (ρ : nat -> nat) (p : list (list nat)) : nat
  := match p with nil => 0 | m :: p => nxm_den ρ m + nxp_den ρ p end.

Fixpoint nxp_copies (k : nat) : list (list nat)
  := match k with 0 => nil | S k => nil :: nxp_copies k end.

Fixpoint nxp_mul (p q : list (list nat)) : list (list nat)
  := match p with nil => nil | m :: p => list_map (app m) q ++ nxp_mul p q end.

Fixpoint nx_poly (e : nexpr) : list (list nat)
  := match e with
     | nx_var i => [[i]]
     | nx_cst k => nxp_copies k
     | nx_add a b => nx_poly a ++ nx_poly b
     | nx_mul a b => nxp_mul (nx_poly a) (nx_poly b)
     end.

Example nx_poly_two_x : nx_poly (nx_mul (nx_cst 2) (nx_var 0)) = [[0], [0]] := idpath.

Lemma nxm_den_app (ρ : nat -> nat) (m m' : list nat)
  : nxm_den ρ (m ++ m') = nxm_den ρ m * nxm_den ρ m'.
Proof.
  induction m as [|i m IH]; cbn.
  - exact (nat_add_zero_r _)^.
  - rewrite IH. apply nat_mul_assoc.
Qed.

Lemma nxp_den_app (ρ : nat -> nat) (p q : list (list nat))
  : nxp_den ρ (p ++ q) = nxp_den ρ p + nxp_den ρ q.
Proof.
  induction p as [|m p IH]; cbn; [reflexivity |].
  rewrite IH. apply nat_add_assoc.
Qed.

Lemma nxp_den_map_app (ρ : nat -> nat) (m : list nat) (q : list (list nat))
  : nxp_den ρ (list_map (app m) q) = nxm_den ρ m * nxp_den ρ q.
Proof.
  induction q as [|m' q IH]; cbn.
  - exact (nat_mul_zero_r _)^.
  - rewrite nxm_den_app, IH. exact (nat_dist_l _ _ _)^.
Qed.

Lemma nxp_den_mul (ρ : nat -> nat) (p q : list (list nat))
  : nxp_den ρ (nxp_mul p q) = nxp_den ρ p * nxp_den ρ q.
Proof.
  induction p as [|m p IH]; cbn; [reflexivity |].
  rewrite nxp_den_app, nxp_den_map_app, IH. exact (nat_dist_r _ _ _)^.
Qed.

Lemma nxp_den_copies (ρ : nat -> nat) (k : nat) : nxp_den ρ (nxp_copies k) = k.
Proof.
  induction k as [|k IH]; [reflexivity |]. exact (ap S IH).
Qed.

Lemma nx_poly_den (ρ : nat -> nat) (e : nexpr) : nxp_den ρ (nx_poly e) = nx_den ρ e.
Proof.
  induction e as [i | k | a IHa b IHb | a IHa b IHb]; cbn.
  - exact (ap (fun x => x + 0) (nat_mul_one_r _) @ nat_add_zero_r _).
  - apply nxp_den_copies.
  - rewrite nxp_den_app, IHa, IHb. reflexivity.
  - rewrite nxp_den_mul, IHa, IHb. reflexivity.
Qed.

(** * 3. Sorting *)

Fixpoint nx_leb (a b : nat) : Bool
  := match a, b with
     | 0, _ => true
     | S _, 0 => false
     | S a, S b => nx_leb a b
     end.

(** Lexicographic order on sorted monomials. *)
Fixpoint nxm_leb (m m' : list nat) : Bool
  := match m, m' with
     | nil, _ => true
     | _ :: _, nil => false
     | i :: m, j :: m' =>
         if nx_leb i j then (if nx_leb j i then nxm_leb m m' else true) else false
     end.

Fixpoint nxm_ins (i : nat) (m : list nat) : list nat
  := match m with
     | nil => [i]
     | j :: m' => if nx_leb i j then i :: m else j :: nxm_ins i m'
     end.

Fixpoint nxm_sort (m : list nat) : list nat
  := match m with nil => nil | i :: m => nxm_ins i (nxm_sort m) end.

Fixpoint nxp_ins (m : list nat) (p : list (list nat)) : list (list nat)
  := match p with
     | nil => [m]
     | m' :: p' => if nxm_leb m m' then m :: p else m' :: nxp_ins m p'
     end.

Fixpoint nxp_sort (p : list (list nat)) : list (list nat)
  := match p with nil => nil | m :: p => nxp_ins m (nxp_sort p) end.

Definition nx_norm (e : nexpr) : list (list nat)
  := nxp_sort (list_map nxm_sort (nx_poly e)).

(** [y·x + x·x + 1] and [1 + x·x + x·y] have one normal form. *)
Example nx_norm_commute
  : nx_norm (nx_add (nx_add (nx_mul (nx_var 1) (nx_var 0)) (nx_mul (nx_var 0) (nx_var 0)))
                    (nx_cst 1))
    = nx_norm (nx_add (nx_cst 1) (nx_add (nx_mul (nx_var 0) (nx_var 0))
                                        (nx_mul (nx_var 0) (nx_var 1))))
  := idpath.

Example nx_norm_value
  : nx_norm (nx_add (nx_mul (nx_var 1) (nx_var 0)) (nx_cst 1)) = [nil, [0, 1]]
  := idpath.

Lemma nxm_den_ins (ρ : nat -> nat) (i : nat) (m : list nat)
  : nxm_den ρ (nxm_ins i m) = ρ i * nxm_den ρ m.
Proof.
  induction m as [|j m IH]; cbn; [reflexivity |].
  destruct (nx_leb i j); cbn; [reflexivity |].
  rewrite IH, !nat_mul_assoc, (nat_mul_comm (ρ j)). reflexivity.
Qed.

Lemma nxm_den_sort (ρ : nat -> nat) (m : list nat) : nxm_den ρ (nxm_sort m) = nxm_den ρ m.
Proof.
  induction m as [|i m IH]; cbn; [reflexivity |].
  rewrite nxm_den_ins, IH. reflexivity.
Qed.

Lemma nxp_den_ins (ρ : nat -> nat) (m : list nat) (p : list (list nat))
  : nxp_den ρ (nxp_ins m p) = nxm_den ρ m + nxp_den ρ p.
Proof.
  induction p as [|m' p IH]; cbn; [reflexivity |].
  destruct (nxm_leb m m'); cbn; [reflexivity |].
  rewrite IH, !nat_add_assoc, (nat_add_comm (nxm_den ρ m')). reflexivity.
Qed.

Lemma nxp_den_sort (ρ : nat -> nat) (p : list (list nat))
  : nxp_den ρ (nxp_sort p) = nxp_den ρ p.
Proof.
  induction p as [|m p IH]; cbn; [reflexivity |].
  rewrite nxp_den_ins, IH. reflexivity.
Qed.

Lemma nxp_den_map_sort (ρ : nat -> nat) (p : list (list nat))
  : nxp_den ρ (list_map nxm_sort p) = nxp_den ρ p.
Proof.
  induction p as [|m p IH]; cbn; [reflexivity |].
  rewrite nxm_den_sort, IH. reflexivity.
Qed.

Theorem nx_norm_den (ρ : nat -> nat) (e : nexpr) : nxp_den ρ (nx_norm e) = nx_den ρ e.
Proof.
  unfold nx_norm. rewrite nxp_den_sort, nxp_den_map_sort. apply nx_poly_den.
Qed.

Theorem nx_norm_sound (ρ : nat -> nat) (a b : nexpr) (h : nx_norm a = nx_norm b)
  : nx_den ρ a = nx_den ρ b.
Proof.
  exact ((nx_norm_den ρ a)^ @ ap (nxp_den ρ) h @ nx_norm_den ρ b).
Qed.

(** * 4. The tactic [nat_norm] *)

(** The position of [x] in the list [l] of atoms. *)
Ltac nx_index x l :=
  lazymatch l with
  | cons x _ => constr:(0)
  | cons _ ?l' => let n := nx_index x l' in constr:(S n)
  end.

Ltac nx_atoms t l :=
  lazymatch t with
  | nat_add ?a ?b => let l := nx_atoms a l in nx_atoms b l
  | nat_mul ?a ?b => let l := nx_atoms a l in nx_atoms b l
  | O => l
  | S ?a => nx_atoms a l
  | _ => match l with
         | _ => let _ := nx_index t l in l
         | _ => constr:(cons t l)
         end
  end.

Ltac nx_quote t l :=
  lazymatch t with
  | nat_add ?a ?b => let x := nx_quote a l in let y := nx_quote b l in constr:(nx_add x y)
  | nat_mul ?a ?b => let x := nx_quote a l in let y := nx_quote b l in constr:(nx_mul x y)
  | O => constr:(nx_cst 0)
  | S ?a => let x := nx_quote a l in constr:(nx_add (nx_cst 1) x)
  | _ => let n := nx_index t l in constr:(nx_var n)
  end.

Ltac nat_norm :=
  lazymatch goal with
  | |- @paths nat ?a ?b =>
      let l := nx_atoms a (@nil nat) in
      let l := nx_atoms b l in
      let x := nx_quote a l in
      let y := nx_quote b l in
      refine (nx_norm_sound (nx_env l) x y _);
      first [ exact idpath | fail 1 "nat_norm: the sides differ as polynomials" ]
  | |- _ => fail "nat_norm: the goal is not an equation in nat"
  end.

Example nat_norm_binomial (x y : nat)
  : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y.
Proof. nat_norm. Qed.

(** The square gap of [DioConvex]: [p² + (p + d)² = 2p(p + d) + d²]. *)
Example nat_norm_sq_gap (p d : nat)
  : p * p + (p + d) * (p + d) = (p * (p + d) + p * (p + d)) + d * d.
Proof. nat_norm. Qed.
