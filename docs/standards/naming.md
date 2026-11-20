# Naming

**Files** are `PascalCase.v`, named after the subject or, for a single
ported theorem, after the source's identifier in PascalCase
(StatProofBook `var-mean` becomes `VarMean.v`).

**Theorems and lemmas** are `snake_case` of the form
`<object>_<property>`: `var_mean`, `concat_paths`, `lub_unique`. A
single-theorem file names its main result after the file
(`VarMean.v` proves `var_mean`). Helper lemmas that exist only to split
a proof take the main name plus a suffix: `var_mean_expand`.

**Definitions** are `snake_case` nouns: `variance`, `gpaths_of_length`.
Records and classes are `PascalCase`: `SpecA`, `IsDirected`.

**Hypothesis names** follow Coq-HoTT: `` `{Funext} ``,
`` `{Univalence} ``, `{X : Type}`, `(R : Relation X)`; a named binder
for the classical hypotheses is `` `{lem : ExcludedMiddle} `` and
`` `{ua : Univalence} ``. Where each is bound is in
[proofs.md](proofs.md), "What a theorem may assume".

**Notation** stays inside a declared scope (`hierarchy_scope` for the
operation classes, `dcpo_scope` in order theory)
and is opened per file with `Local Open Scope`, never globally.

**One name, one statement.** A declaration name is defined in one
file under `theories/`. A second file that needs the statement imports
it or uses the generic lemma it instantiates; it does not prove a copy.
Two distinct notions that share a name are listed, with why they
differ, in `scripts/duplicate_names.txt`, and `scripts/check_standards.py`
fails on any other name declared in two files. Declarations marked
`Local` or `#[local]` are file-private and not checked. The check
exists because most of the early known-defect fixes removed a duplicate,
and one lemma was re-proved in a new file hours after it was merged.

**Why:** a reader should be able to guess the lemma name from the
statement, and the file name from the source identifier, without a
search. These are the conventions the ported files already follow; the
rule records them so new files match.
