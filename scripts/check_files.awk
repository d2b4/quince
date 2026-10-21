# The per-file checks of check_standards.sh in one pass over every .v
# file, so that the script starts one process instead of one per file
# and line (2026-10-20). Run with gawk: it uses BEGINFILE, ENDFILE, RT
# and \y. Each rule, and the text of each message, is the one the shell
# loops had; check_standards.sh says which standard each enforces.
#
# Input, from the environment: MAX_LINES, AXIOM_FILES (space-separated
# paths), LICENSE_ALLOWED and STDLIB_ALLOWED (regex alternations), and
# LAYER_IMPORTS (entries "layer=dir dir ...;"). The environment, not -v,
# because -v would read the backslashes of the regexes as escapes.
#
# Output, one line per finding, fields separated by \037, in the order
# the shell loops printed them:
#   R1 msg           a failure of the per-file checks
#   W1 msg           a warning of the per-file checks
#   N1 notice msg    a failure unless the file notice exists (the shell
#                    tests it, as [ -f ] did)
#   X2 file          a file that imports Quince.Experiments
#   R3 msg           a failure of the layer-import check
# The 2 and 3 lines come after every 1 line, since the shell checks
# that ran between them must keep their place.

BEGIN {
    S = "\037"
    max_lines = ENVIRON["MAX_LINES"] + 0
    license_allowed = ENVIRON["LICENSE_ALLOWED"]
    license_re = "^ *License: (" license_allowed ")"
    stdlib_re = "^(" ENVIRON["STDLIB_ALLOWED"] ")$"
    n = split(ENVIRON["AXIOM_FILES"], a, " ")
    for (i = 1; i <= n; i++) axiom_ok[a[i]] = 1
    n = split(ENVIRON["LAYER_IMPORTS"], a, ";")
    for (i = 1; i <= n; i++) {
        if (a[i] == "") continue
        k = a[i]; sub(/=.*/, "", k)
        v = a[i]; sub(/^[^=]*=/, "", v)
        layer[k] = v
    }
    nlate = 0
}

BEGINFILE {
    f = FILENAME
    first_ok = 0; nl = 0; ndef = 0; nstd = 0
    admitted = 0; stuck = 0; pre = 0; axiom = 0; trailing = 0
    hdr_done = 0; lic = 0; apache = 0; notice = ""; changes = 0; cc = 0
    experiments = 0
    if (match(f, /^theories\/[A-Za-z]+\//)) {
        own = substr(f, 10, RLENGTH - 10)
    } else own = f
    checked = (own in layer)
    # Reading layer[own] would create it, so only for a listed layer.
    allowed = " " (checked ? layer[own] : "") " "
    may_analysis = (own == "Analysis" || index(allowed, " Analysis "))
    may_numbers = (index(allowed, " Numbers ") > 0)
}

{
    if (RT == "\n") nl++
    if (FNR == 1 && /^\(\*\*/) first_ok = 1
    if (/\yDefined\./ && !/Defined\.[[:space:]]*\(\*/) def[++ndef] = FNR
    if (/^ *Admitted\./) admitted = 1
    if (/TODO: stuck/) stuck = 1
    if (/theory_hott|stats_book\/|y20[0-9][0-9]\/m[0-9]/) pre = 1
    if (/^From Stdlib Require/) {
        mods = $0
        sub(/^From Stdlib Require (Import|Export) /, "", mods)
        sub(/\.$/, "", mods)
        m = split(mods, w, " ")
        for (i = 1; i <= m; i++)
            if (w[i] !~ stdlib_re) std[++nstd] = w[i]
    }
    if (/^ *Axiom /) axiom = 1
    if (/[[:space:]]+$/) trailing = 1
    # The header runs to the first line with "*)", that line included.
    if (!hdr_done) {
        if ($0 ~ license_re) lic = 1
        if (/^ *License: Apache-2\.0/) apache = 1
        if (notice == "" && match($0, /docs\/sources\/licenses\/[A-Za-z0-9._-]+/))
            notice = substr($0, RSTART, RLENGTH)
        if (/^ *Changes:/) changes = 1
        if (/License: CC BY-SA 4.0/) cc = 1
        if (index($0, "*)")) hdr_done = 1
    }
    if (/^From Quince\.Experiments/) experiments = 1
    if (checked && /^From Quince\./) layer_line($0)
}

# The layer rule: a layer imports HoTT, Hierarchy, its own directory and
# those LAYER_IMPORTS lists; one that may import Analysis may also
# import Numbers/Linarith, and no other file of Numbers.
function layer_line(line,   dir, mods) {
    if (match(line, /^From Quince\.[A-Za-z]+/)) dir = substr(line, 13, RLENGTH - 12)
    else dir = line
    if (dir == "Numbers" && own != "Numbers" && may_analysis && !may_numbers) {
        mods = line
        sub(/^From Quince\.Numbers Require (Import |Export )?/, "", mods)
        sub(/\.$/, "", mods)
        if (mods != "Linarith")
            late[++nlate] = "R3" S f " (layer " own ") imports Quince.Numbers modules other than Linarith"
        return
    }
    if (dir != own && dir != "Hierarchy" && !index(allowed, " " dir " "))
        late[++nlate] = "R3" S f " (layer " own ") imports from Quince." dir
}

ENDFILE {
    if (!first_ok) print "R1" S f " does not start with a (** ... *) docstring"
    if (nl > max_lines)
        print "W1" S f " has " nl " lines (guideline " max_lines "; split by subject, never compress)"
    for (i = 1; i <= ndef; i++)
        print "R1" S f ":" def[i] " ends a proof in Defined. with no comment saying why it stays transparent (use Qed., or add (* computes: ... *) or (* data: ... *))"
    if (admitted && !stuck) print "R1" S f " uses Admitted without a 'TODO: stuck' marker"
    if (pre) print "R1" S f " names a pre-Quince location"
    for (i = 1; i <= nstd; i++)
        print "R1" S f " imports Stdlib module " std[i] " (not in allow-list)"
    if (axiom && !(f in axiom_ok))
        print "R1" S f " declares an Axiom but is not in the axiom allow-list"
    if (trailing) print "R1" S f " has trailing whitespace"
    # With no "*)" in the file there is no header, and so no license.
    if (!hdr_done) { lic = 0; apache = 0; cc = 0 }
    if (!lic) print "R1" S f " header has no 'License:' line naming one of: " license_allowed
    if (apache) {
        sub(/\.$/, "", notice)
        print "N1" S notice S f " is Apache-2.0 but its header names no existing notice in docs/sources/licenses/"
        if (!changes) print "R1" S f " is Apache-2.0 but its header has no 'Changes:' line"
    }
    if (f ~ /^theories\/StatsBook\// && !cc)
        print "R1" S f " is in theories/StatsBook (CC BY-SA 4.0) but its header says otherwise"
    if (experiments) late[++nlate] = "X2" S f
}

END {
    for (i = 1; i <= nlate; i++) if (late[i] ~ /^X2/) print late[i]
    for (i = 1; i <= nlate; i++) if (late[i] ~ /^R3/) print late[i]
}
