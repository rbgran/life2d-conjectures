#!/usr/bin/env bash
# Build all 9 Lean 4 proof suites and run the standalone phoenix-density verifier.
# Fails (exit 1) on any build error, any compiler warning, or any occurrence of "sorry".
set -u
export PATH="$HOME/.elan/bin:$PATH"
ROOT="$(cd "$(dirname "$0")" && pwd)"
SUITES="agar_density pop_growth_bound line_dieout still_life_finitization phoenix_density phoenix_odd goe_conjectures b34s23_still_lifes agar_crawlers"
fail=0
command -v lake >/dev/null 2>&1 || { echo "ERROR: lake not found (install elan: https://github.com/leanprover/elan)"; exit 1; }

for s in $SUITES; do
  echo "=================================================================="
  echo "== $s: lake build"
  echo "=================================================================="
  log="$(mktemp)"
  start=$(date +%s)
  ( cd "$ROOT/$s/lean4" && lake build ) >"$log" 2>&1
  rc=$?
  cat "$log"
  warns=$(grep -c -i 'warning' "$log")
  errs=$(grep -c -i 'error' "$log")
  sorrys=$(grep -c "declaration uses 'sorry'\|sorryAx" "$log")
  if [ $rc -ne 0 ] || [ "$warns" -ne 0 ] || [ "$errs" -ne 0 ] || [ "$sorrys" -ne 0 ]; then
    echo "FAIL: $s (exit $rc, errors $errs, warnings $warns, sorry $sorrys)"
    fail=1
  else
    echo "PASS: $s (exit 0, 0 errors, 0 warnings, 0 sorry, $(( $(date +%s) - start )) s)"
  fi
  # source-level check: look for a real 'sorry' token outside comments
  if ! python3 "$ROOT/check_no_sorry.py" "$ROOT/$s/lean4"; then
    echo "FAIL: $s contains a 'sorry' in its Lean sources"
    fail=1
  fi
  rm -f "$log"
done

echo "=================================================================="
echo "== phoenix_density: python3 verify.py"
echo "=================================================================="
if ( cd "$ROOT/phoenix_density" && python3 verify.py ); then
  echo "PASS: phoenix_density/verify.py"
else
  echo "FAIL: phoenix_density/verify.py"; fail=1
fi

echo "=================================================================="
if [ $fail -eq 0 ]; then
  echo "ALL 9 LEAN 4 SUITES + phoenix_density/verify.py PASSED"
else
  echo "SOME CHECKS FAILED"
fi
exit $fail
