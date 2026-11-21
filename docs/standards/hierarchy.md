# Hierarchy

**Every structure is defined once, as a refinement of one tower.** A
mathematical structure (preorder, lattice, monoid, ring, DCPO, ordered
field) has exactly one definition in `theories/`. A new structure names
its parent in the tower and inherits the parent's operations and laws;
it never restates them. Two files that define the same notion are a
defect, whichever source each came from.

## Three kinds of declaration

The tower is built from three kinds of declaration, in the style of
Coq-HoTT's `Classes` and of Mathlib, and nothing else.

**Operation classes** carry one operation over an explicit carrier and
nothing more:

```coq
Class Meet (A : Type) := meet : A -> A -> A.
Class Le   (A : Type) := le   : A -> A -> Type.
```

**Property classes** are `IsX` predicates over a carrier and its
operations. They are `hProp`-valued, so proofs of them are irrelevant
and they can be inferred:

```coq
Class IsMeetSemiLattice (A : Type) `{Meet A} := {
  meet_assoc : forall x y z : A, meet x (meet y z) = meet (meet x y) z ;
  meet_comm  : forall x y : A, meet x y = meet y x ;
  meet_idem  : forall x : A, meet x x = x }.

Class IsLattice (A : Type) `{Meet A, Join A} := {
  lattice_meet_semilattice :: IsMeetSemiLattice A ;
  lattice_join_semilattice :: IsJoinSemiLattice A ;
  meet_absorb : forall x y : A, meet x (join x y) = x ;
  join_absorb : forall x y : A, join x (meet x y) = x }.
```

**Structure records** bundle a carrier with its operations and an `IsX`
proof, for the one purpose of quantifying over structures or forming
them into a type:

```coq
Record Lattice := {
  lattice_carrier :> Type ;
  lattice_meet :: Meet lattice_carrier ;
  lattice_join :: Join lattice_carrier ;
  lattice_is_lattice :: IsLattice lattice_carrier }.
```

The record adds no field the classes do not have. A theorem about all
lattices takes `{A : Type} `{IsLattice A}`; a construction that returns
a lattice, or a set of lattices, uses the record. Nothing else bundles.

## Rules

**The carrier is an explicit parameter.** A class or record never packs
the carrier where a parameter would do. Sharing between two structures
on the same carrier must be visible from the statement.

**A refinement adds, never restates.** `IsBoundedLattice A` extends
`IsLattice A` with a top and a bottom; it does not repeat the lattice
laws. The parent is a field marked `::` so instances chain.

**A structure a carrier can carry twice takes its operations as
explicit arguments.** A ring is a monoid under addition and under
multiplication, so `IsMonoid` is `IsMonoid op unit` over an explicit
operation and `IsRing A` asks for `IsAbGroup plus zero neg` and
`IsMonoid mult one`. A structure that a carrier carries at most once
(a lattice, a ring, an order) reads its operations from the operation
classes.

**Derived operations are definitions, not fields.** The order of a
lattice is `Definition lattice_le x y := meet x y = x`, with an instance
`Le A` declared from it, not a record field that must be supplied.

**Instances are exported, local or named** (owner, 2026-11-20). An
instance is `#[export]`, which a plain `Instance` is in Rocq 9.1: it is
active in a file that imports its module, not in one that loads the
module only through another file. A global instance is active in every
file that loads its module, even indirectly, so the file's imports do
not show all it depends on, and removing an import can change a file
further up.

- `Global Instance`, `#[global] Instance` and `Global Existing
  Instance` are used only where inference is the intended interface,
  with a comment on the same line or the line before that says why.
  `scripts/check_standards.py` fails on a line a batch adds without
  one. A review judges whether the reason holds.
- Instances introduced for one file are `Local Instance` with a name,
  so a proof can pass `@lemma A inst` when inference fails.
- **No orphan instances.** An instance lives in the file of its class
  or of its type, so that whoever imports both finds it.
- The conventions apply to new files and to the lines a batch writes
  for another reason. The existing global instances (about 900 on
  2026-11-20) are converted together by one script, as a batch of their
  own (owner, 2026-11-20, evening), not one by one.

**A structure definition never requires `Funext`, `Univalence` or
`ExcludedMiddle`;** a theorem about it may. Where a theorem binds them
is in [proofs.md](proofs.md), "What a theorem may assume".

**Sigma types are not packaging.** `{f : A -> B & is_monotone f}` is
acceptable as the carrier of a subobject once, at the point where a
sub-DCPO or sub-type is formed. It is not acceptable as the interface
of a structure: a monotone map is a record or a class, with named
projections, so that `.1` and `.2` do not spread through consumers.

**One definition per concept across sources.** Before defining a
structure, search `theories/` and the [concept map](../concept-map.md)
for it. A source that defines a notion Quince already has is ported
onto Quince's definition, with the translation recorded in the ledger
row. A source that defines the same notion differently gets a
`Lemma`/`Definition` pair showing the two agree, in the file of the
existing definition.

**Names follow the kind.** Operation classes are nouns (`Meet`, `Plus`);
property classes are `Is` plus the structure (`IsLattice`); structure
records are the structure (`Lattice`); laws inside a class are
`<operation>_<property>` as in [naming.md](naming.md).

## Why

Both source libraries fail this rule internally. Coq-HoTT has lattices
in `Classes`, in `Algebra`, and implicitly in `WildCat`; UniMath has
several constructions of the reals and several notions of order. Quince
exists to have one of each. Unbundled classes over an explicit carrier
are the form in which results compose: a theorem proved for `IsLattice
A` applies to every lattice-shaped thing in the tree, including ones
defined later. A bundled record proves the theorem for the record only.
The first day of automated porting produced a bundled `Record Lattice`
with its own carrier and laws; nothing proved about it applied to any
other order in the library, and it had to be refounded as the lattice
classes in `theories/Hierarchy/`.

**Checked by:** `scripts/check_standards.py`, for
duplicate structures: two `Class`, `Record` or `Structure`
declarations with two or more braced fields fail when their parameters
and field types coincide, up to the names of parameters and fields,
unless `scripts/duplicate_structures.txt` lists each with why they
differ. A single-field class is an operation class and is not
compared. Also for packed carriers: a `Class`
with a field that is a type (`Type`, `Set`, `HSet`) fails, and so
does a `Record` or `Structure` with such a field beside a law field
of its own, one whose conclusion relates two terms by `=`, `<>`, an
order or `<~>`; the laws belong in a property class over the carrier,
which the record carries as a field, as `Lattice` carries `IsLattice`.
A record whose type field is not a carrier, such as the index of a
family into a parameter, is listed in `scripts/packed_carriers.txt`
with why.
