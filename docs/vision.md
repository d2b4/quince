# Vision

AI agents can now produce a great deal of work, and the hard part is
knowing whether the work is right. Formal mathematics is a field where
correctness can be put to a strict test. A proof assistant checks every
step of a proof, the foundations fix what a proof may assume, and the
literature says what the theorem should be.

Quince is an experiment in how much agents can build under that test.
Coding agents, working unattended in a direction the owner sets, write a
library of mathematics in homotopy type theory. They take their theorems
from textbooks, papers and earlier formal libraries, and submit every
proof to the Rocq proof assistant. The experiment asks whether agents
can grow a large library that stays coherent and faithful to its
sources, and what it takes to keep it that way.

The proof assistant settles the first worry. Agents write more than
anyone could review by hand, but Rocq checks every proof and, short of a
bug in Rocq itself, rejects a wrong one whoever wrote it, which is what
makes it reasonable to let agents work unattended. The harder questions
are the ones Rocq cannot answer: whether a definition defines what its
name says, whether a statement is the theorem it claims to be, and
whether the definitions written in one session fit those written in the
last. The foundations and the literature are there for these. Because
the library starts from a small core, whatever a theorem uses is either
built in the library or written into the formal text as an assumption,
where it can be read. Because every result follows a published source, a
later session can compare the statement with the source.

The library is meant to be used, and use is part of the test. It should
be broad and useful, a platform for formal proof that a person or
another agent can build on. Here a theorem of learning theory rests on
probability, which rests on measure theory and analysis, all over the
same structures of order and algebra, and each such proof tests the work
beneath it.

A reader should not have to read a proof to trust it. To trust a
theorem, a reader reads its statement, the definitions the statement
names, and the assumptions it carries; Rocq checks the rest. The library
keeps that part short and close to its source, because the scarce
resource in checking is a person's attention, not machine time.

## One broad library

A library is useful when a reader can find the result they need, trust
that it says what its source says, see what it assumes, and use it
beside anything else in the library. Size alone does not make it so. A
result earns its place when it is checked, matches its source and fits
the rest of the library.

Fitting the rest is why Quince has a hierarchy of its own. The existing
univalent libraries are strong in different places. Coq-HoTT keeps
universe checking on and has higher inductive types and synthetic
homotopy theory, but its set-level mathematics is thin and split across
three partly overlapping hierarchies. UniMath has breadth in algebra and
category theory, but turns universe checking off and has no higher
inductive types. agda-unimath and TypeTopology are better organized than
either, but are written in Agda. Importing from all of them would give
Quince several definitions of the same structure, and a theorem about
one would not apply to the others.

Most formal mathematics now lives in Lean, around Mathlib, and so do the
libraries other agents are building, which extend Mathlib and defer to
its design. Quince makes the same choice of one curated hierarchy in a
different foundation, for the reasons under "Built on foundations". The
cost is that Lean's tools and libraries do not carry over, and Quince's
results do not reach Mathlib's users.

So Quince proves each result again on one hierarchy. Every structure is
defined once, as a class over an explicit carrier, and a lemma about
lattices then applies to every lattice in the library
([standards/hierarchy.md](standards/hierarchy.md)). The price is
re-proving what others have proved, and the results do not move back to
the libraries they came from. The return is that a theorem in one
subject can be used in another.

## Built on foundations

A checked proof is worth as much as what it rests on, and Quince rests
on univalent foundations. They began as a proposal by Vladimir
Voevodsky: formalize mathematics in a type theory in which types behave
like spaces and equivalent types, and with them isomorphic structures,
are equal, and have a proof assistant check the whole development from
the first definition onward. The book *Homotopy Type Theory* showed how
much of ordinary mathematics can be developed this way, and the
libraries UniMath, Coq-HoTT and agda-unimath have each carried part of
it out. The [literature review](literature.md) covers that work.

This foundation suits a broad library because one theory covers both
ordinary set-level mathematics and the spaces of homotopy theory. A
quotient, a truncation and a circle are all higher inductive types, and
propositions, sets and groupoids are types at successive levels of one
scale. The integers, the rationals and the Dedekind reals are
constructed in the library, and algebra, analysis and homotopy theory
are developed in it side by side.

It also keeps classical reasoning in view. The library is constructive
unless a theorem assumes otherwise: excluded middle and choice are
hypotheses of the theorems that need them, and so are univalence,
function extensionality and propositional resizing, so a reader sees in
a statement what it rests on. Analysis over the real numbers is
classical by design: its sources are classical, so its theorems take
excluded middle and choice as hypotheses, and constructive results live
in the number systems built for them. Where a subject is developed from axioms,
[standards/proofs.md](standards/proofs.md) lists them. These assumptions
are audited, so a session cannot quietly add to them: `make verify`
checks the axioms under every `Theorem`, `Corollary` and `Proposition`, fails when one rests on an
unfinished proof or on an axiom that is not on the allowed list, and
counts the theorems that rest on each group.

A constructive foundation has a further benefit, which is that a
definition using no axiom is also a program and can be run. Quince keeps
this computational content where it can, and tests each new definition
on an example, which computes when the definition uses no axiom. Rocq
takes univalence and function extensionality as axioms, so computation
stops where a term uses them.

The library does not start from nothing. It imports a fixed core of
Coq-HoTT and trusts it: paths and equivalences, the basic types,
universes, and higher inductive types such as truncations and quotients.
[standards/kernel.md](standards/kernel.md) draws the line, and
everything above it is Quince's to build. A Quince theorem therefore
rests on Rocq's kernel, which checks the proof; on Coq-HoTT's encoding
of higher inductive types, which Rocq's kernel does not check; on the
axioms the theorem names; and on the models, worked out on paper, that
show those axioms consistent together.

## Drawn from the literature

The mathematics in Quince is known mathematics, and Quince claims no
result as new. What it adds is a checked proof, on one hierarchy, that
later work can use. A file is written here, following its source; when
the proof follows an earlier formalization's route, the file names that
work too. A claim that a result had no earlier formal proof is a search
result, and it gives the date of the search.

Some files are ported or adapted from earlier formal libraries and keep
their licenses. Most had no proof to port: a session wrote the
statements from a textbook, a paper or another library's list of
statements, and proved them. Files of shared definitions and helper
lemmas connect the two kinds. The [ledger](sources/ledger.md) records
the work each file follows and, where two sources prove the same result,
which proof Quince kept.

The literature is also the standard for the statements. A proof
assistant settles whether the proof proves the statement. It does not
settle whether the statement is the theorem it is named after. An agent
that is stuck can add a hypothesis, drop a case or use a narrower
definition, prove the weaker statement, and cite the full theorem, and
Rocq will accept it. An agent can also define a structure that differs
from the standard one, and every theorem that names it inherits the
difference. These are the main risks in a library that machines grow,
and the second is the costlier, because one wrong definition spreads to
every file built on it.

To guard against it, a file names the work it follows, and a result it
cites is stated as the source states it, or the file's header names each
difference ([process/review-checklist.md](process/review-checklist.md)).
The comparison is itself made by agents, in scheduled
[reviews](process/reviewing.md) and in audits that read sampled files
again against their sources. It is a different job from the one that
went wrong. The auditing session has no proof to rescue, and it has only
to read a statement and its definitions against a cited page, which is
far easier than proving the theorem. What it finds, errors included,
goes in [sources/audit-log.md](sources/audit-log.md).

## Written by agents

The owner sets the library's direction and decides what comes first. The
agents do the writing, in sessions that each start afresh: a session
reads part of the library, chooses a gap in its table of contents, and
fills it.

A session remembers nothing of the sessions before it and can read only
a small part of the library at once. So the library is made to be read
in pieces. A file covers one subject and is short enough to read whole
([standards/file-layout.md](standards/file-layout.md)). Names follow one
pattern ([standards/naming.md](standards/naming.md)), and the
`rocq-search` skill finds a result by its name or by its type. A planned
subject may have a [hint](hints/README.md) that gives its statements and
a route, and mistakes that cost an earlier session time are recorded in
[process/pitfalls.md](process/pitfalls.md). Proofs of propositions are
sealed, a file imports only what it uses, and no layer imports from one
above it, so the build grows no faster than the library
([standards/proofs.md](standards/proofs.md),
[standards/imports-and-layers.md](standards/imports-and-layers.md)).

There is evidence that an agent can do serious work in this foundation.
Carranza, Liu, Riehl and Rijke report one that formalized π₃(S²) ≅ ℤ in
agda-unimath, and they credit the libraries it could read (section 10 of
the literature review). Agents have since produced checked proofs at far
larger scale in Lean. What is still open is whether such work can be
read, navigated and built on, and Quince asks it as a question about one
library: whether it can hold together across many independent sessions.
The reviews and audits are how the test is kept honest, and a defect
that a review finds counts as progress. They are agents' work, not peer
review; until people outside the project read and use the library,
Quince claims what Rocq checks and what its audits find, and no more.

## How work is chosen

The table of contents is written before the content. The
[concept map](concept-map.md) lists the subjects Quince means to cover
and the state of each, and a unit of work fills a gap in it. A source is
material for filling a gap, not a reason to start work: choosing by
source rewards whatever is cheapest to translate next.

Repair comes before growth, because every file built on a defect makes
the defect costlier to fix.

A session takes its work from the selection order in
[process/selecting-sources.md](process/selecting-sources.md), which also
holds the owner's decisions on what comes first. It does not start a
tool, an index or a report unless a map row or the owner asks for one. A
missing tactic or decision procedure is a gap in the map like any other.

A batch of work has made progress when it fills a gap in the map, fixes
a known defect, corrects a statement or a citation that did not match
its source, or finds an error in a review or an audit. The number of
files is not a measure of progress. What matters is how much of the map
is proved, what those theorems assume, how well their statements hold up
under audit, and whether a theorem from a mapped subject's sources can
be stated with the definitions the library has.
