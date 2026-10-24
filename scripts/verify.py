#!/usr/bin/env python3
"""Run `make verify` in the foreground and print only what failed.

The whole output goes to a log file; the terminal gets the failing
lines (build errors with their message, standards and assumption
failures, test failures, make's own error lines) and then one summary
line: the exit status, the elapsed time, the log's path and the last
line of output, which after a clean run is the assumption audit's count.
A run longer than the timeout is stopped, with its whole process group,
and exits 124, as timeout(1) does. The default timeout, 570 s, keeps a
call inside a 10-minute tool limit; on a built tree `make verify` takes
about 7 s (2026-10-23). Standard library only.

Usage: verify.py [--timeout SECONDS] [--log PATH] [-- COMMAND ...]
       (COMMAND defaults to `make verify`; scripts/test_verify.py
       passes its own)
"""

import os
import re
import signal
import subprocess
import sys
import tempfile
import time

DEFAULT_TIMEOUT = 570
MAX_SHOWN = 60

# A line that starts a failure report.
FAIL_START = re.compile(
    r'^File "[^"]*", line \d+'           # Rocq and dune error locations
    r"|^Error\b|^\S.*\bError:"          # Rocq, dune and Python errors
    r"|^standards: |^assumptions: (?!\d+ theorems rest only)"
    r"|^FAIL\b|^FAILED\b|^Traceback "
    r"|^make: \*\*\*|^make\[\d+\]: \*\*\*"
    r"|\bKilled\b|\bout of memory\b"
    r"|\(exit \d+\)|exited with code \d+"  # dune's failed commands
)
# A report from Rocq or dune ("File ..." or "Error...") runs on to the
# next blank line, at most REPORT_LINES lines, since Rocq's multi-line
# messages are not indented; any other report takes only the indented
# lines under it.
ROCQ_START = re.compile(r'^File "[^"]*", line \d+|^Error')
CONTINUES = re.compile(r"^\s+\S")
REPORT_LINES = 20


def failing_lines(lines):
    """The failure reports in [lines], each with its continuation lines."""
    shown = []
    rocq = in_report = False
    taken = 0
    for line in lines:
        if (in_report and rocq and line.strip() and taken < REPORT_LINES
                and not line.startswith('File "')):
            shown.append(line)
            taken += 1
        elif FAIL_START.search(line):
            shown.append(line)
            in_report, rocq, taken = True, bool(ROCQ_START.search(line)), 1
        elif in_report and not rocq and CONTINUES.match(line):
            shown.append(line)
        else:
            in_report = False
    return shown


def main(argv):
    timeout = DEFAULT_TIMEOUT
    log_path = None
    command = ["make", "verify"]
    args = list(argv)
    while args:
        a = args.pop(0)
        if a == "--timeout":
            timeout = float(args.pop(0))
        elif a == "--log":
            log_path = args.pop(0)
        elif a == "--":
            command = args
            break
        else:
            print("usage: verify.py [--timeout SECONDS] [--log PATH] [-- COMMAND ...]", file=sys.stderr)
            return 2
    if log_path is None:
        fd, log_path = tempfile.mkstemp(prefix="quince-verify-", suffix=".log")
        os.close(fd)

    start = time.monotonic()
    with open(log_path, "w") as log:
        proc = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            status = proc.wait(timeout=timeout)
            timed_out = False
        except subprocess.TimeoutExpired:
            timed_out = True
            for sig in (signal.SIGTERM, signal.SIGKILL):
                try:
                    os.killpg(proc.pid, sig)
                except ProcessLookupError:
                    break
                try:
                    proc.wait(timeout=10)
                    break
                except subprocess.TimeoutExpired:
                    continue
            status = 124
    elapsed = time.monotonic() - start

    with open(log_path, errors="replace") as log:
        lines = log.read().splitlines()
    shown = failing_lines(lines) if status != 0 else []
    for line in shown[:MAX_SHOWN]:
        print(line)
    if len(shown) > MAX_SHOWN:
        print(f"... {len(shown) - MAX_SHOWN} more failing lines in the log")
    last = next((l for l in reversed(lines) if l.strip()), "")
    what = f"timed out after {timeout:g}s" if timed_out else f"exit {status}"
    print(f"verify: {what} in {elapsed:.1f}s; log {log_path}; last line: {last}")
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
