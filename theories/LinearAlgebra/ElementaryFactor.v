(** An invertible matrix is a product of row switches and clearings
    and an upper triangular matrix. Gaussian elimination
    ([Elimination.elimination_pivoted]) multiplies by one clearing and
    one switch per pivot ([elimination_found_def]), so following its
    induction on the columns lists those factors, together with the list
    of their inverses in the opposite order: a switch is its own inverse,
    and the inverse of the clearing [clear_matrix c k], [c k = 0], is the
    clearing [clear_matrix (- c) k]. For an invertible [A] the eliminated
    matrix [E A] has all its pivots, so it is upper triangular with a
    non-zero diagonal ([Invertible.pivoted_full_upper]), and [A] is the
    product of the inverses' list and [E A] ([invertible_factor]).

    Original, after Tao, *An Introduction to Measure Theory* (2011),
    Exercise 1.1.11 (3), pp. 11–12, for the route through elementary
    transformations.

    Contents:
    1. Products of switches and clearings
    2. Elimination as a product
    3. Invertible matrices

    Layer: LinearAlgebra.
    Dependencies: LinearMap, Echelon, ClearColumn, RowSwitch,
    Elimination, BackSubstitution, Invertible; Algebra FreeModule,
    Matrix, MatrixRing, CRingTactic; Hierarchy List, FinSets, FinNat,
    Operations,
    Notations, Monoid, Ring, Field; HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets FinNat Operations Notations Monoid Ring Field.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing CRingTactic.
From Quince.LinearAlgebra Require Import LinearMap Echelon ClearColumn RowSwitch Elimination
  BackSubstitution Invertible.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section ElementaryFactor.

  Context `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F}.

  (** * 1. Products of switches and clearings *)

  Definition is_switch_or_clear {n : nat} (E : matrix (R := F) n n) : Type
    := ({r1 : Fin n & {r2 : Fin n & E = switch_row_matrix r1 r2}}
        + {c : Fin n -> F & {k : Fin n & ((c k = 0) * (E = clear_matrix c k))%type}})%type.

  Fixpoint all_switch_or_clear {n : nat} (l : list (matrix (R := F) n n)) : Type
    := match l with
       | nil => Unit
       | E :: l => (is_switch_or_clear E * all_switch_or_clear l)%type
       end.

  Definition matrix_product {n : nat} (l : list (matrix (R := F) n n)) : matrix (R := F) n n
    := fold_right matrix_mult (identity_matrix n) l.

  Example matrix_product_cons {n : nat} (E : matrix (R := F) n n) (l : list (matrix n n))
    : matrix_product (E :: l) = matrix_mult E (matrix_product l) := idpath.

  Example all_switch_or_clear_nil {n : nat} : all_switch_or_clear (n := n) nil := tt.

  Example is_switch_or_clear_switch {n : nat} (r1 r2 : Fin n)
    : is_switch_or_clear (switch_row_matrix r1 r2) := inl (r1; (r2; idpath)).

  Lemma matrix_product_app {n : nat} (l1 l2 : list (matrix (R := F) n n))
    : matrix_product (app l1 l2) = matrix_mult (matrix_product l1) (matrix_product l2).
  Proof.
    induction l1 as [| E l1 IH].
    - exact (matrix_mult_identity_l _)^.
    - change (matrix_mult E (matrix_product (app l1 l2))
              = matrix_mult (matrix_mult E (matrix_product l1)) (matrix_product l2)).
      rewrite IH. exact (matrix_mult_assoc _ _ _).
  Qed.

  Lemma all_switch_or_clear_app {n : nat} (l1 l2 : list (matrix (R := F) n n))
    (a1 : all_switch_or_clear l1) (a2 : all_switch_or_clear l2)
    : all_switch_or_clear (app l1 l2).
  Proof.
    induction l1 as [| E l1 IH]; [exact a2 |]. exact (fst a1, IH (snd a1)).
  Qed.

  (** The inverse of a clearing is a clearing. *)
  Lemma unclear_matrix {n : nat} (c : Fin n -> F) (k : Fin n)
    : matrix_of_hom (unclear_map c k) = clear_matrix (fun i => - c i) k.
  Proof.
    apply matrix_of_hom_ext. intros v. apply path_forall; intros i.
    change (v i + c i * v k = v i - (- c i) * v k). cring_paths.
  Qed.

  (** * 2. Elimination as a product *)

  Lemma elimination_found_factors {m n : nat} (C : matrix (R := F) m (S n)) (p : nat)
    `{!IsPivoted (matrix_init C) p} (i0 : Fin m) (q0 : (p <= fin_to_nat i0)%nat)
    (r0 : C i0 (inr tt) <> 0)
    : {c : Fin m -> F & {k : Fin m & ((c k = 0)
        * ((elimination_found C p i0 q0 r0).1
           = matrix_mult (clear_matrix c k) (switch_row_matrix k i0)))%type}}.
  Proof.
    refine (_; (_; (_, idpath))). apply pivot_coef_low. rewrite pivot_row_nat. exact (leq_refl p).
  Qed.

  Theorem elimination_factored {m n : nat} (A : matrix (R := F) m n)
    : {l : list (matrix (R := F) m m)
        & (all_switch_or_clear l
           * {l' : list (matrix m m)
               & (all_switch_or_clear l' * matrix_inverse (matrix_product l) (matrix_product l'))%type}
           * {p : nat & IsPivoted (matrix_mult (matrix_product l) A) p})%type}.
  Proof.
    revert A; induction n as [| n IH]; intro A.
    - exact (nil; ((tt, (nil; (tt, matrix_inverse_identity m))), (0%nat; ispivoted_width_zero _))).
    - destruct (IH (matrix_init A)) as [l [[al [l' [al' e]]] [p hp]]].
      destruct (search_nonzero (fun i => matrix_mult (matrix_product l) A i (inr tt)) p)
        as [[i0 [q0 r0]] | z].
      + destruct (elimination_found_factors (matrix_mult (matrix_product l) A) p i0 q0 r0)
          as [c [k [ck g]]].
        pose proof (snd (elimination_found (matrix_mult (matrix_product l) A) p
                           (IsPivoted0 := hp) i0 q0 r0).2) as hG.
        rewrite g in hG.
        assert (ic : matrix_inverse (clear_matrix c k)
                       (matrix_mult (clear_matrix (fun i => - c i) k) (identity_matrix m))).
        { rewrite matrix_mult_identity_r, <- unclear_matrix. exact (clear_matrix_inverse c k ck). }
        assert (al2 : all_switch_or_clear
                        (app l' (switch_row_matrix k i0 :: clear_matrix (fun i => - c i) k :: nil))).
        { apply (all_switch_or_clear_app _ _ al').
          refine (inl (k; (i0; idpath)), (inr (_; (k; (_, idpath))), tt)).
          change (- c k = 0). rewrite ck. cring_paths. }
        refine (clear_matrix c k :: switch_row_matrix k i0 :: l;
                (((inr (c; (k; (ck, idpath))), (inl (k; (i0; idpath)), al)), (_; (al2, _))),
                 (S p; _))).
        * rewrite matrix_product_app.
          refine (transport (fun X => matrix_inverse X _) (matrix_mult_assoc _ _ _)^
                    (matrix_inverse_mult _ _ _ _ e
                       (matrix_inverse_mult _ _ _ _ (switch_row_matrix_inverse k i0) ic))).
        * refine (transport (fun X => IsPivoted X (S p)) _ hG).
          exact ((matrix_mult_assoc _ _ _) @ ap (fun X => matrix_mult X A) (matrix_mult_assoc _ _ _)^).
      + exact (l; ((al, (l'; (al', e))),
                   (p; pivoted_extend (matrix_mult (matrix_product l) A) p (IsPivoted0 := hp) z))).
  Qed.

  (** * 3. Invertible matrices *)

  Theorem invertible_factor {n : nat} (A B : matrix (R := F) n n) (inv : matrix_inverse A B)
    : {l : list (matrix (R := F) n n)
        & (all_switch_or_clear l
           * {U : matrix (R := F) n n
               & (is_upper_triangular U * diagonal_nonzero U
                  * (A = matrix_mult (matrix_product l) U))%type})%type}.
  Proof.
    destruct (elimination_factored A) as [l [[al [l' [al' e]]] [p hp]]].
    destruct (leq_dichotomy n p) as [h | h].
    - destruct (pivoted_full_upper (matrix_mult (matrix_product l) A) p h) as [u d].
      refine (l'; (al', (matrix_mult (matrix_product l) A; ((u, d), _)))).
      refine ((matrix_mult_identity_l A)^ @ ap (fun X => matrix_mult X A) (snd e)^ @ _).
      exact (matrix_mult_assoc _ _ _)^.
    - elim (zero_row_no_right_inverse (matrix_mult (matrix_product l) A)
              (matrix_mult B (matrix_product l')) (fin_of_nat p h)
              (pivoted_zero _ (transport (fun t => (p <= t)%nat) (fin_of_nat_to_nat p h)^
                                 (leq_refl p)))).
      refine ((matrix_mult_assoc _ _ _)^ @ _ @ fst e). apply ap.
      refine (matrix_mult_assoc _ _ _ @ _ @ matrix_mult_identity_l _).
      exact (ap (fun X => matrix_mult X (matrix_product l')) (fst inv)).
  Qed.

End ElementaryFactor.
