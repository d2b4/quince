(** Signatures and algebras of universal algebra. A signature has a set
    of sorts and a set of operation symbols; each symbol has a finite
    arity [n], a sort for each of its [n] arguments and a sort for its
    value. An algebra for a signature has a set for each sort and, for
    each symbol, an operation from the product of the argument sets to
    the value set. No equations are imposed: groups, rings and modules
    are algebras for suitable signatures that also satisfy laws. Two
    algebras are equal when their carriers are equal and the operations
    agree along that path, the carriers being sets.

    Re-proved from Coq-HoTT Algebra.Universal.Algebra ([Signature],
    [Operation], [Algebra], [issig_algebra], [path_algebra],
    [path_ap_carriers_path_algebra], [path_path_algebra]; the module
    names no author). The arities are restated as finite, [Fin n] for
    a natural number [n], as in Coq-HoTT's Classes.interfaces.ua_algebra,
    so that quotient algebras exist without a choice principle; the
    upstream module allows an arbitrary type of argument positions.

    Contents:
    1. Signatures
    2. Algebras
    3. Paths of algebras

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Universal.Algebra; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 153 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.

(** * 1. Signatures *)

Record Signature := Build_Signature {
  ua_sort : Type ;
  ua_symbol : Type ;
  ua_arity : ua_symbol -> nat ;
  ua_dom : forall u : ua_symbol, Fin (ua_arity u) -> ua_sort ;
  ua_cod : ua_symbol -> ua_sort ;
  ishset_ua_sort :: IsHSet ua_sort ;
  ishset_ua_symbol :: IsHSet ua_symbol }.

Arguments ua_arity {_} u.
Arguments ua_dom {_} u i.
Arguments ua_cod {_} u.

(** One sort, a binary symbol [true] and a constant [false]: the
    signature of pointed magmas. *)
Definition pointed_magma_signature : Signature
  := Build_Signature Unit Bool (fun u => if u then 2%nat else 0%nat) (fun _ _ => tt) (fun _ => tt) _ _.

Example pointed_magma_arity : @ua_arity pointed_magma_signature true = 2%nat := idpath.

Notation Carriers σ := (ua_sort σ -> Type).

Notation DomOperation A u := (forall i : Fin (ua_arity u), A (ua_dom u i)) (only parsing).

Definition Operation {σ : Signature} (A : Carriers σ) (u : ua_symbol σ) : Type
  := DomOperation A u -> A (ua_cod u).

(** * 2. Algebras *)

Record UAlgebra {σ : Signature} := Build_UAlgebra {
  carriers : Carriers σ ;
  ops : forall u : ua_symbol σ, Operation carriers u ;
  ishset_carriers :: forall s : ua_sort σ, IsHSet (carriers s) }.

Arguments UAlgebra : clear implicits.
Arguments Build_UAlgebra {σ} carriers ops {ishset_carriers}.
Coercion carriers : UAlgebra >-> Funclass.

(** The natural numbers under addition and zero. *)
Definition nat_pointed_magma : UAlgebra pointed_magma_signature
  := Build_UAlgebra (σ := pointed_magma_signature) (fun _ => nat)
       (fun u => match u with
                 | true => fun a => nat_add (a (inl (inr tt))) (a (inr tt))
                 | false => fun _ => O
                 end).

Example nat_pointed_magma_unit : ops nat_pointed_magma false (Empty_ind _) = O := idpath.

Definition SigUAlgebra (σ : Signature) : Type
  := {c : Carriers σ & {_ : forall u, Operation c u & forall s, IsHSet (c s)}}.

Lemma issig_ualgebra (σ : Signature) : SigUAlgebra σ <~> UAlgebra σ.
Proof. issig. Defined. (* data: an equivalence, which path_ualgebra applies *)

(** * 3. Paths of algebras *)

Lemma path_ualgebra `{Funext} {σ : Signature} (A B : UAlgebra σ) (p : carriers A = carriers B)
  (q : transport (fun c => forall u, Operation c u) p (ops A) = ops B)
  : A = B.
Proof.
  apply (ap (issig_ualgebra σ)^-1)^-1; cbn.
  apply (path_sigma' _ p).
  refine (transport_sigma p _ @ _).
  apply path_sigma_hprop.
  exact q.
Defined. (* computes: path_ap_carriers_path_ualgebra unfolds it *)

Lemma path_ap_carriers_path_ualgebra `{Funext} {σ : Signature} (A B : UAlgebra σ)
  (p : carriers A = carriers B)
  (q : transport (fun c => forall u, Operation c u) p (ops A) = ops B)
  : ap carriers (path_ualgebra A B p q) = p.
Proof.
  destruct A as [A a ha], B as [B b hb]; cbn in p, q.
  destruct p, q.
  unfold path_ualgebra, path_sigma_hprop, path_sigma_uncurried.
  cbn -[center].
  by destruct (center (ha = hb)).
Qed.

Lemma path_path_ualgebra_issig {σ : Signature} {A B : UAlgebra σ} (p q : A = B)
  (r : ap (issig_ualgebra σ)^-1 p = ap (issig_ualgebra σ)^-1 q)
  : p = q.
Proof.
  set (e := equiv_ap (issig_ualgebra σ)^-1 A B).
  by apply (@equiv_inv _ _ (ap e) (isequiv_ap _ _)).
Qed.

Lemma path_path_ualgebra `{Funext} {σ : Signature} {A B : UAlgebra σ} (p q : A = B)
  (r : ap carriers p = ap carriers q)
  : p = q.
Proof.
  apply path_path_ualgebra_issig.
  unshelve eapply path_path_sigma.
  - transitivity (ap carriers p); [by destruct p |].
    transitivity (ap carriers q); [exact r | by destruct q].
  - apply path_ishprop.
Qed.
