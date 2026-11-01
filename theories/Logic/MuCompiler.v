(** The compiler from µ-recursive algorithms to Minsky machines.
    [mu_code] chooses, by recursion on the algorithm, the code family
    of each constructor: the base programs of [MuCompile], then
    [mu_comp_code], [mu_rec_code] and [mu_min_code] over the families
    of the parts. [mu_code_compiles] (Theorem 10.4) says that the
    result properly compiles the algorithm under the constraints of
    Theorem 10.4. With the arguments in the registers [0] to [k - 1],
    the result in [k] and spare registers from [k + 1], the machine
    halts from label [1] exactly when the algorithm returns a value, so
    the domain of a µ-recursive algorithm is MM-recognisable
    ([mu_recognisable], Theorem 10.5) and Diophantine
    ([mu_dom_diophantine], by the DPRM theorem).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 10.2, Theorems 10.4 and 10.5, p. 35:26. The
    paper's Theorem 10.5 bounds the registers by [k + 1 + n]; here
    [mm_recognisable] does not bound them, and [drel_mm_recognisable]
    finds the bound.

    Contents:
    1. The compiler (Theorem 10.4)
    2. Halting as MM-recognisable (Theorem 10.5)

    Layer: Logic.
    Dependencies: Hierarchy List, FinSets, FinNat; Logic Minsky,
    MinskyGadgets, MuRecursive, MuCompile, MuCompileComp, MuCompileRec,
    MuCompileMin, Diophantine, DioMinsky; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets FinNat.
From Quince.Logic Require Import Minsky MinskyGadgets MuRecursive MuCompile MuCompileComp
  MuCompileRec MuCompileMin Diophantine DioMinsky.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. The compiler (Theorem 10.4) *)

(** The code family of an algorithm, by recursion on it. *)
Fixpoint mu_code {k : nat} (f : mualg k) : nat -> nat -> nat -> nat -> list mm_instr
  := match f with
     | mu_cst n => fun i _ r m => mm_clear i r m ++ mm_incs r n
     | mu_zero => fun i _ r m => mm_clear i r m
     | mu_succ => fun i p r m => mm_read i p r m (S m) ++ mm_incs r 1
     | @mu_prj _ q => fun i p r m => mm_read i (fin_to_nat q + p) r m (S m)
     | @mu_comp _ _ f g => mu_comp_code (mu_code f) (fun q => mu_code (g q))
     | @mu_rec k f g => mu_rec_code (k := k) (mu_code f) (mu_code g)
     | @mu_min k f => mu_min_code (k := k) (mu_code f)
     end.

Example mu_code_zero : mu_code mu_zero 0 0 1 2 = mm_dec 1 2 :: mm_dec 2 0 :: nil := idpath.

(** Theorem 10.4: [mu_code f] properly compiles [f]. *)
Theorem mu_code_compiles `{Funext} {k : nat} (f : mualg k) : mu_compiles f (mu_code f).
Proof.
  induction f as [n | | | k q | k n f IHf g IHg | k f IHf g IHg | k f IHf].
  - exact (fun i p r m hr _ _ => mu_compiled_cst n i p r m hr).
  - exact (fun i p r m hr _ _ => mu_compiled_zero i p r m hr).
  - exact (fun i p r m hr hn hm => mu_compiled_succ i p r m hr hn hm).
  - exact (fun i p r m hr hn hm => mu_compiled_prj q i p r m hr hn hm).
  - exact (mu_compiled_comp f g _ _ IHf IHg).
  - exact (mu_compiled_rec f g _ _ IHf IHg).
  - exact (mu_compiled_min f _ IHf).
Qed.

(** * 2. Halting as MM-recognisable (Theorem 10.5) *)

(** The machine of [f : mualg k]: arguments from [0], result in [k],
    spare registers from [k + 1], started at label [1]. *)
Definition mu_machine {k : nat} (f : mualg k) : list mm_instr := mu_code f 1 0 k (S k).

Example mu_machine_zero : mu_machine mu_zero = mm_dec 1 3 :: mm_dec 2 1 :: nil := idpath.

(** Theorem 10.5: the machine of [f] halts from [(1, ν)], [ν] zero
    from [k] on, exactly when [f] returns a value on the first [k]
    values of [ν]. *)
Theorem mu_recognisable `{Funext} {k : nat} (f : mualg k)
  : mm_recognisable k (fun ν => hexists (fun x => mu_rel f (fun q => ν (fin_to_nat q)) x)).
Proof.
  exists (mu_machine f). intro ν.
  assert (hn : ~ ((0 <= k) * (k < k + 0))).
  { intros [_ l]. rewrite nat_add_zero_r in l. exact (lt_irrefl _ l). }
  assert (hm : k + 0 <= S k) by (rewrite nat_add_zero_r; exact _).
  destruct (mu_code_compiles f 1 0 k (S k) _ hn hm (fun q => ν (fin_to_nat q)) (vpad k ν)
              (fun u l => vpad_geq k ν u (leq_succ_l l))
              (fun q => (ap (vpad k ν) (nat_add_zero_r _)) @ vpad_lt k ν _ (is_bounded_fin_to_nat q)))
    as [hs hc].
  split.
  - apply Trunc_rec. intros [x hx]. refine (tr (_; (tr (hs x hx), _))).
    apply (snd (mm_out_iff _ _ _)). right. rewrite nat_add_comm. exact _.
  - exact hc.
Defined. (* data: the machine *)

(** The domain of a µ-recursive algorithm is Diophantine. *)
Theorem mu_dom_diophantine `{Funext} {k : nat} (f : mualg k)
  : IsDiophantine (fun v : Fin k -> nat => hexists (fun x => mu_rel f v x)).
Proof.
  exact (dprm _ (mu_recognisable f)).
Defined. (* data: the equation *)
