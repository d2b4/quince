#!/usr/bin/env python3
"""One definition of a chart: rename the uses of `Chart.IsChart`'s fields.

`Differential/Chart.IsChart` becomes a definition for
`Differential/ModelChart.IsModelChart` at `fvec n` (open foundation gap
"One definition of a chart", owner 2026-11-20). This script rewrites the
other files under `theories/` that use its fields:

- `chart_<field>` becomes `modelchart_<field>`, for the eight fields;
- the named argument `(IsChart := c)` becomes `(IsModelChart := c)`;
- `Build_IsChart` becomes `Build_IsModelChart`;
- a file that now names a `modelchart_` field or `Build_IsModelChart`
  and does not import `ModelChart` gets it in its
  `From Quince.Differential Require Import` line, in place of `Chart`
  when the file names nothing else of `Chart`, before it when it does,
  and first when it does not import `Chart`.

`Differential/Chart.v` itself is edited by hand. A one-off script of a
mechanical change (docs/process/entry/mechanical-change.md): the batch
that finishes the change deletes it.

    python3 scripts/chart_fields.py          # count only
    python3 scripts/chart_fields.py --write  # edit the files
"""

import re
import subprocess
import sys

FIELDS = ("open_dom", "open_cod", "maps_to", "maps_from", "left", "right",
          "open_image", "open_preimage")
FIELD_RE = re.compile(r"\bchart_(" + "|".join(FIELDS) + r")\b")
NAMED_RE = re.compile(r"\(IsChart\s*:=")
BUILD_RE = re.compile(r"\bBuild_IsChart\b")
IMPORT_RE = re.compile(r"From Quince\.Differential Require Import([^.]*)\.")
SKIP = {"theories/Differential/Chart.v"}
# What Differential/Chart declares besides the fields.
CHART_NAMES_RE = re.compile(
    r"\b(IsChart|open_fvec|chart_phi_inj|chart_psi_inj"
    r"|chart_transition_(open|into|inv)|ischart_modelchart|modelchart_ischart"
    r"|ischart_id|ischart_id_left|modelchart_ischart_roundtrip)\b")


def rewrite(text):
    """Return the rewritten text and the number of call sites changed."""
    n = 0
    text, k = FIELD_RE.subn(r"modelchart_\1", text)
    n += k
    text, k = NAMED_RE.subn("(IsModelChart :=", text)
    n += k
    text, k = BUILD_RE.subn("Build_IsModelChart", text)
    n += k
    if n == 0:
        return text, 0
    ms = list(IMPORT_RE.finditer(text))
    if not ms:
        raise ValueError("no From Quince.Differential import")
    # The import statement that holds Chart, if any, else the first.
    m = next((x for x in ms if re.search(r"\bChart\b", x.group(1))), ms[0])
    names = m.group(1).split()
    if "ModelChart" not in names:
        body = m.group(1)
        if re.search(r"\bChart\b", body):
            keep = CHART_NAMES_RE.search(text) is not None
            body = re.sub(r"\bChart\b", "ModelChart Chart" if keep else "ModelChart",
                          body, count=1)
        else:
            body = " ModelChart" + body
        text = text[:m.start(1)] + body + text[m.end(1):]
    return text, n


def main():
    write = "--write" in sys.argv[1:]
    files = subprocess.run(["git", "ls-files", "theories"], capture_output=True,
                           text=True, check=True).stdout.split()
    changed, skipped, sites = [], [], 0
    for f in files:
        if not f.endswith(".v") or f in SKIP:
            continue
        with open(f, encoding="utf-8") as h:
            old = h.read()
        try:
            new, n = rewrite(old)
        except ValueError as e:
            skipped.append((f, str(e)))
            continue
        if n:
            changed.append((f, n))
            sites += n
            if write:
                with open(f, "w", encoding="utf-8") as h:
                    h.write(new)
    for f, n in changed:
        print(f"{f}: {n}")
    for f, why in skipped:
        print(f"skipped {f}: {why}")
    print(f"{len(changed)} files, {sites} call sites, {len(skipped)} skipped")


if __name__ == "__main__":
    main()
