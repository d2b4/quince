(** Isomorphic algebras are equal. An isomorphism of algebras is a
    homomorphism whose maps are equivalences; being one is a
    proposition, so two isomorphisms are equal when their maps are.
    Under [Univalence] a family of equivalences between the carriers is
    a path between the carrier families, along which transport is the
    family itself; transporting an operation along it conjugates the
    operation by the equivalences, which gives the target's operation
    exactly when the family is a homomorphism. So an isomorphism gives
    a path of algebras, and the map from paths to isomorphisms is an
    equivalence: the structure identity principle for algebras.

    Re-proved from Coq-HoTT Classes.theory.ua_isomorphic ([Isomorphic],
    [issig_isomorphic], [id_isomorphic], [isomorphic_id],
    [path_isomorphic], [path_hset_isomorphic], [isequiv_isomorphic_id])
    and the section [path_isomorphism] of
    Classes.theory.ua_homomorphism ([path_operations_equiv],
    [path_isomorphism]); the modules name no author. The transport of
    an operation is computed once for its family of arguments rather
    than by recursion on the symbol's type, and the carriers being sets,
    two isomorphisms are equal when their maps are.

    Contents:
    1. Isomorphisms
    2. Transport along a family of equivalences
    3. Isomorphic algebras are equal
    4. Paths are isomorphisms

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Classes.theory.ua_isomorphic,
    Classes.theory.ua_homomorphism (`path_isomorphism`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 523 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.Algebra Require Import UAlgebra UAHom UASubalgebra.

(** * 1. Isomorphisms *)

Definition issig_isuaiso {σ : Signature} {A B : UAlgebra σ} (f : forall s, A s -> B s)
  : {_ : IsUAHom f & forall s, IsEquiv (f s)} <~> IsUAIso f
  := ltac:(issig).

Global Instance ishprop_isuaiso `{Funext} {σ : Signature} {A B : UAlgebra σ}
  (f : forall s, A s -> B s)
  : IsHProp (IsUAIso f).
Proof. exact (istrunc_equiv_istrunc _ (issig_isuaiso f)). Qed.

Record UAIsomorphic {σ : Signature} (A B : UAlgebra σ) : Type := Build_UAIsomorphic {
  uaiso_map : forall s, A s -> B s ;
  isuaiso_uaiso :: IsUAIso uaiso_map }.

Arguments Build_UAIsomorphic {σ A B} uaiso_map {isuaiso_uaiso}.
Arguments uaiso_map {σ A B} _ s _.
Arguments isuaiso_uaiso {σ A B} _.
Coercion uaiso_map : UAIsomorphic >-> Funclass.

Definition issig_uaisomorphic {σ : Signature} (A B : UAlgebra σ)
  : {f : forall s, A s -> B s & IsUAIso f} <~> UAIsomorphic A B
  := ltac:(issig).

Lemma path_uaisomorphic `{Funext} {σ : Signature} {A B : UAlgebra σ} (F G : UAIsomorphic A B)
  (p : uaiso_map F = uaiso_map G)
  : F = G.
Proof.
  apply (ap (issig_uaisomorphic A B)^-1)^-1.
  apply path_sigma_hprop. exact p.
Qed.

Definition uaiso_equiv {σ : Signature} {A B : UAlgebra σ} (F : UAIsomorphic A B) (s : ua_sort σ)
  : A s <~> B s
  := Build_Equiv _ _ (F s) _.

Definition uaiso_id {σ : Signature} (A : UAlgebra σ) : UAIsomorphic A A
  := Build_UAIsomorphic (fun s (x : A s) => x).

Example uaiso_id_apply {σ : Signature} (A : UAlgebra σ) (s : ua_sort σ) (x : A s)
  : uaiso_id A s x = x := idpath.

(** A path of algebras is an isomorphism. *)
Definition uaiso_of_path {σ : Signature} {A B : UAlgebra σ} (p : A = B) : UAIsomorphic A B
  := match p with idpath => uaiso_id A end.

Lemma uaiso_of_path_apply {σ : Signature} {A B : UAlgebra σ} (p : A = B) (s : ua_sort σ) (x : A s)
  : uaiso_of_path p s x = transport (fun C : UAlgebra σ => C s) p x.
Proof. by destruct p. Qed.

(** * 2. Transport along a family of equivalences *)

Section TransportFamily.

  Context {σ : Signature}.

  Lemma transport_carriers_apD10 {A B : Carriers σ} (p : A = B) (s : ua_sort σ) (x : A s)
    : transport (fun C : Carriers σ => C s) p x = transport idmap (apD10 p s) x.
  Proof. by destruct p. Qed.

  Lemma transport_operation {A B : Carriers σ} (p : A = B) (u : ua_symbol σ) (α : Operation A u)
    : transport (fun C : Carriers σ => Operation C u) p α
      = fun b => transport (fun C : Carriers σ => C (ua_cod u)) p
                   (α (fun i => transport (fun C : Carriers σ => C (ua_dom u i)) p^ (b i))).
  Proof. by destruct p. Qed.

  Context `{Univalence} {A B : Carriers σ} (f : forall s, A s <~> B s).

  (** The path of carrier families that [f] gives. *)
  Definition path_equiv_family : A = B := path_forall A B (fun s => path_universe (f s)).

  Lemma transport_path_equiv_family (s : ua_sort σ) (x : A s)
    : transport (fun C : Carriers σ => C s) path_equiv_family x = f s x.
  Proof.
    refine (transport_carriers_apD10 _ s x @ _).
    unfold path_equiv_family. rewrite apD10_path_forall.
    apply transport_path_universe.
  Qed.

  Lemma transport_path_equiv_family_V (s : ua_sort σ) (y : B s)
    : transport (fun C : Carriers σ => C s) path_equiv_family^ y = (f s)^-1 y.
  Proof.
    apply (equiv_inj (f s)). rewrite <- transport_path_equiv_family.
    rewrite transport_pV. symmetry. apply eisretr.
  Qed.

  Lemma transport_operation_path_equiv_family (u : ua_symbol σ) (α : Operation A u)
    : transport (fun C : Carriers σ => Operation C u) path_equiv_family α
      = fun b => f (ua_cod u) (α (fun i => (f (ua_dom u i))^-1 (b i))).
  Proof.
    rewrite transport_operation. funext b.
    rewrite transport_path_equiv_family. do 2 apply ap. funext i.
    apply transport_path_equiv_family_V.
  Qed.

End TransportFamily.

(** * 3. Isomorphic algebras are equal *)

Section PathUAIso.

  Context `{Univalence} {σ : Signature} {A B : UAlgebra σ}.

  Lemma transport_ops_uaiso (F : UAIsomorphic A B)
    : transport (fun c : Carriers σ => forall u, Operation c u) (path_equiv_family (uaiso_equiv F))
        (ops A)
      = ops B.
  Proof.
    funext u. rewrite transport_forall_constant, transport_operation_path_equiv_family.
    funext b. refine (oppreserving_hom F u _ @ _). apply ap. funext i. apply eisretr.
  Qed.

  Definition path_uaiso (F : UAIsomorphic A B) : A = B
    := path_ualgebra A B (path_equiv_family (uaiso_equiv F)) (transport_ops_uaiso F).

  (** Coq-HoTT's [path_isomorphism]: an isomorphism given by its maps. *)
  Definition path_isuaiso (f : forall s, A s -> B s) `{!IsUAIso f} : A = B
    := path_uaiso (Build_UAIsomorphic f).

  Lemma transport_path_uaiso (F : UAIsomorphic A B) (s : ua_sort σ) (x : A s)
    : transport (fun C : UAlgebra σ => C s) (path_uaiso F) x = F s x.
  Proof.
    refine (transport_compose (fun c : Carriers σ => c s) carriers _ x @ _).
    unfold path_uaiso. rewrite path_ap_carriers_path_ualgebra.
    exact (transport_path_equiv_family (uaiso_equiv F) s x).
  Qed.

End PathUAIso.

(** * 4. Paths are isomorphisms *)

Section EquivPathUAIso.

  Context `{Univalence} {σ : Signature}.

  Lemma uaiso_of_path_uaiso {A B : UAlgebra σ} (F : UAIsomorphic A B)
    : uaiso_of_path (path_uaiso F) = F.
  Proof.
    apply path_uaisomorphic. funext s x.
    exact (uaiso_of_path_apply _ s x @ transport_path_uaiso F s x).
  Qed.

  Lemma path_uaiso_id (A : UAlgebra σ) : path_uaiso (uaiso_id A) = idpath.
  Proof.
    apply path_path_ualgebra. unfold path_uaiso. rewrite path_ap_carriers_path_ualgebra.
    unfold path_equiv_family. cbn.
    refine (ap (path_forall A A) (path_forall _ _ (fun s => path_universe_1)) @ _).
    apply path_forall_1.
  Qed.

  Lemma path_uaiso_of_path {A B : UAlgebra σ} (p : A = B) : path_uaiso (uaiso_of_path p) = p.
  Proof. destruct p. apply path_uaiso_id. Qed.

  Global Instance isequiv_uaiso_of_path (A B : UAlgebra σ) : IsEquiv (@uaiso_of_path σ A B)
    := isequiv_adjointify _ path_uaiso uaiso_of_path_uaiso path_uaiso_of_path.

  Definition equiv_path_uaisomorphic (A B : UAlgebra σ) : (A = B) <~> UAIsomorphic A B
    := Build_Equiv _ _ _ (isequiv_uaiso_of_path A B).

End EquivPathUAIso.

Example equiv_path_uaisomorphic_idpath `{Univalence} {σ : Signature} (A : UAlgebra σ)
  (s : ua_sort σ) (x : A s)
  : equiv_path_uaisomorphic A A idpath s x = x
  := idpath.
