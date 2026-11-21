# Licensing

The repository is MIT (`LICENSE` at the root) except where a directory
says otherwise. Ported material brings obligations with it; these rules
keep every obligation visible in the tree and checked by the script.

## Rules

**Every file header ends with a `License:` line** naming one of the
licenses in the allow-list in `scripts/check_standards.py`: `MIT`,
`CC BY-SA 4.0`, `UniMath license`, `BSD 2-clause`, `Apache-2.0`. The
line also says where the notice lives when the license requires one to
be kept. The script rejects a header without it.

**Share-alike material lives in its own directory with its own
`LICENSE`.** Today that is `theories/StatsBook/` (CC BY-SA 4.0, adapted
from StatProofBook). Every file in such a directory declares that
license; the script checks the directory. Share-alike files never move
into an MIT directory, and MIT files never move into a share-alike one
without the move being a deliberate relicensing.

**Upstream notices are kept verbatim** in `docs/sources/licenses/`, one
file per source, with the URL, commit, and date retrieved at the top.
The root `NOTICE` lists them. Permissive licenses (UniMath, BSD) allow
derived work under MIT as long as the notice travels with it; keeping
the notice here is what satisfies that condition.

**Apache-2.0 material stays Apache-2.0, and each file says so.** Dan
Blick approved Apache-2.0 sources on 2026-10-18, on condition that their
use is tracked as this rule says. A file adapted or re-proved from an
Apache-2.0 source is derived work and stays under Apache-2.0, as the
files re-proved from Coq-HoTT stay under BSD 2-clause. Its header
carries three things, one for each condition of the license's section 4:

- `License: Apache-2.0; adapted from <source>, notice in
  docs/sources/licenses/<Source>.md`, so the license text reaches
  every recipient (4(a)). The notice file holds the source's license
  verbatim.
- A `Changes:` line saying how the file differs from the upstream
  module, as "prominent notices stating that You changed the files"
  require (4(b)).
- The upstream file's copyright line, copied unchanged, when the
  upstream file has one (4(c)).

When the source ships a `NOTICE` file, its notice file in
`docs/sources/licenses/` keeps that `NOTICE` too, and the root `NOTICE`
repeats its attribution lines (4(d)). The source's ledger file records the
license, the commit, and whether a `NOTICE` exists. The script rejects
an Apache-2.0 header that has no `Changes:` line or that names no
existing notice file.

**Attribution is per file, not per repository.** A ported file names
the upstream module or page, its author, and, for CC-licensed
sources, the page URL and date. The header's `Provenance:` line carries the commit.

**A source is admitted only after the license gate**, recorded in the
ledger before any file is written:

1. The license is identified by name and read at its URL; the text is
   saved under `docs/sources/licenses/`.
2. It permits derivative work. Sources with no license, or with
   NonCommercial or NoDerivatives terms, are not ported.
3. Its obligations are listed: notice, attribution fields,
   share-alike. Share-alike sources get their own directory and
   `LICENSE` before the first port.
4. It is added to the table below, and to the allow-list in the
   script if its name is new.

## Sources and their treatment

| Source | License | Treatment |
| --- | --- | --- |
| Coq-HoTT | BSD 2-clause | The kernel directories are a build dependency, imported not copied. Files re-proved from `Classes` (`theories/Hierarchy/`) are derived work kept under BSD 2-clause; the notice is kept verbatim and each header names the module. |
| UniMath | UniMath license (MIT-style) | Translated files are derived work, kept under MIT; the UniMath notice is kept verbatim and cited in each header. |
| StatProofBook | CC BY-SA 4.0 | Formal proofs are treated as adaptations: `theories/StatsBook/` is CC BY-SA 4.0 with its own `LICENSE`, and each file attributes page, author, date, and URL. |
| Rocq Stdlib | LGPL 2.1 | No module is imported (until 2026-11-18 the ring and field tactic modules were). `Reals/Dedekind.v` gives the names of `Raxioms.v` (until 2026-11-18 `Reals/Axioms.v` declared them, in its shape), and the files whose ledger rows name a Stdlib module (`Reals/Inequalities`, `Sum`, `Pow`, `MinMax`, `Abs`, `AbsTriangle`, `Dist`, `Combinatorics/Permutation`) take its statement list as shape only; all are written fresh; nothing is copied. |
| HoTT Book | CC BY-SA 3.0 | Not yet ported. Would need its own share-alike directory, as StatsBook does. |
| FormalML | Apache-2.0 | Gate passed 2026-10-18 at commit `8ee433dc`; no `NOTICE`. Re-proved files are Apache-2.0 under the rule above, notice in `docs/sources/licenses/FormalML.md`. Its `rocq/CertRL/LM/` files carry LGPL-3 headers (the Elfic library) and are not ported. |
| agda-unimath | MIT | Gate passed 2026-10-22 at commit `75518656`; no `NOTICE`, no share-alike. Adapted files stay MIT; the notice is kept verbatim in `docs/sources/licenses/agda-unimath.md` and each header names it and the upstream modules. |
| Mathlib | Apache-2.0 | Gate passed 2026-10-22 at commit `56a00585`; no `NOTICE`, no share-alike. Adapted files stay Apache-2.0 under the rule above, notice in `docs/sources/licenses/Mathlib.md`; files that take only statements from it and prove them afresh are original and MIT. |
| MathComp-Analysis | CeCILL-C | Not on the allow-list (owner decision, Dan Blick, 2026-10-21). Read for statement shapes and proof plans only, as the Rocq Stdlib is: proofs are written fresh, nothing is copied, and none is translated line by line. CeCILL-C counts translations and adaptations as modifications that stay under CeCILL-C (Article 1, "Integrated Contribution"; Article 5.3.2). |
| Coq Library of Undecidability | MPL-2.0 | Not on the allow-list. Read at commit `11c41e06` (2026-10-31) for statement shapes only, as the Rocq Stdlib is: `Combinatorics/CipherOnes` takes the system of `seqs_of_ones_dio` in `theories/H10/Matija/cipher.v` and proves it fresh; nothing is copied or translated. MPL-2.0 keeps modified files under MPL-2.0 (section 3.1), so a port would need an owner decision first. |

## Why

Two of the sources carry conditions that an MIT banner alone does not
meet: UniMath requires its notice to accompany copies, and
StatProofBook requires attribution and share-alike. Treating formal
proofs as adaptations is the conservative reading; it costs one
directory license and a header line, and it removes the need to argue
the point later. Putting the gate before the first port, rather than
at review, keeps a disallowed source from ever entering the tree.

Apache-2.0 adds conditions that the MIT-style licenses do not: changed
files must say they were changed, and a source's `NOTICE` must travel
with derived work. Section 4 lets a derived work carry other terms only
while those conditions are still met, so keeping the files under
Apache-2.0, rather than relicensing them as MIT, is again the
conservative reading. The script's checks keep the tracking from
depending on a session remembering it.
