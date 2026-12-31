#!/usr/bin/env bash
set -euo pipefail

# Reproducibility script for the Lean 4 formalization QLDPCEncodingBarriers.
# Usage:
#   ./scripts/verify_all.sh                     # Full Lean build + axiom check + source scan + optional external checkers
#   ./scripts/verify_all.sh --skip-build        # Skip lake build (used after CI build step)
#   ./scripts/verify_all.sh --skip-leanchecker  # Skip leanchecker (when CI already runs it)
#   ./scripts/verify_all.sh --require-nanoda    # Fail if leanexport/nanoda_bin are unavailable
#   ./scripts/verify_all.sh --skip-external     # Skip both leanchecker and nanoda

SKIP_BUILD=0
SKIP_LEANCHECKER=0
SKIP_NANODA=0
REQUIRE_NANODA=0
for arg in "$@"; do
  case "$arg" in
    --skip-build) SKIP_BUILD=1 ;;
    --skip-leanchecker) SKIP_LEANCHECKER=1 ;;
    --require-nanoda) REQUIRE_NANODA=1 ;;
    --skip-external) SKIP_LEANCHECKER=1; SKIP_NANODA=1 ;;
    *) echo "Unknown argument: $arg" >&2; exit 2 ;;
  esac
done

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

echo "=== [1/6] Lean Source Headers, Challenge Caps & Metadata ==="
python3 scripts/check_lean_sources.py

echo "=== [2/6] Defs.lean & Challenge.lean Checksums ==="
EXPECTED_DEFS_SHA="6056bd4d0c365d6d579bea8ed128cb2a754d7ae4a5c36feafee0e83c72b60084"
EXPECTED_CHALLENGE_SHA="439d52a5193651b7d154450b6b511e314cb35bdfc2d944effe3f52afd5d1e9a6"
if command -v sha256sum >/dev/null 2>&1; then
  ACTUAL_DEFS_SHA="$(sha256sum QLDPCEncodingBarriers/Defs.lean | awk '{print $1}')"
  ACTUAL_CHALLENGE_SHA="$(sha256sum Challenge.lean | awk '{print $1}')"
else
  ACTUAL_DEFS_SHA="$(shasum -a 256 QLDPCEncodingBarriers/Defs.lean | awk '{print $1}')"
  ACTUAL_CHALLENGE_SHA="$(shasum -a 256 Challenge.lean | awk '{print $1}')"
fi
echo "Defs.lean SHA-256:      $ACTUAL_DEFS_SHA"
echo "Challenge.lean SHA-256: $ACTUAL_CHALLENGE_SHA"
if [ "$ACTUAL_DEFS_SHA" != "$EXPECTED_DEFS_SHA" ]; then
  echo "ERROR: QLDPCEncodingBarriers/Defs.lean SHA-256 mismatch (expected $EXPECTED_DEFS_SHA)" >&2
  exit 1
fi
if [ "$ACTUAL_CHALLENGE_SHA" != "$EXPECTED_CHALLENGE_SHA" ]; then
  echo "ERROR: Challenge.lean SHA-256 mismatch (expected $EXPECTED_CHALLENGE_SHA)" >&2
  exit 1
fi
echo "PASS: Defs.lean and Challenge.lean digests match expected checksums."

echo "=== [3/6] Checking for sorry, admit, axiom, opaque, implemented_by, unsafe, native_decide ==="
python3 - <<'PY'
import pathlib, re, sys

def strip_lean_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i+2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            elif src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

proof_files = (
    [pathlib.Path("QLDPCEncodingBarriers.lean"), pathlib.Path("Solution.lean")]
    + sorted(pathlib.Path("QLDPCEncodingBarriers").rglob("*.lean"))
)
patterns = [
    r"\bsorry\b",
    r"\badmit\b",
    r"^\s*(?:(?:private|protected|noncomputable|local)\s+)*axiom\b",
    r"^\s*(?:(?:private|protected|noncomputable|local)\s+)*opaque\b",
    r"\bimplemented_by\b",
    r"\bunsafe\b",
    r"\bnative_decide\b",
]
hits = []
for f in proof_files:
    cleaned = strip_lean_comments(f.read_text(encoding="utf-8"))
    for tok in patterns:
        if re.search(tok, cleaned, flags=re.M):
            hits.append((f.as_posix(), tok))

chal_clean = strip_lean_comments(pathlib.Path("Challenge.lean").read_text(encoding="utf-8"))
chal_sorries = re.findall(r"\bsorry\b", chal_clean)
if len(chal_sorries) != 12:
    hits.append(("Challenge.lean", f"expected exactly 12 sorries, found {len(chal_sorries)}"))
for tok in patterns[1:]:
    if re.search(tok, chal_clean, flags=re.M):
        hits.append(("Challenge.lean", tok))

if hits:
    print("FAIL: forbidden declarations found:", hits, file=sys.stderr)
    sys.exit(1)
print(
    f"PASS: 0 forbidden declarations across {len(proof_files)} proof/library files; "
    f"Challenge.lean has exactly 12 sorries (unproved target theorem statements) and 0 other forbidden tokens."
)
PY

if [ "$SKIP_BUILD" -eq 0 ]; then
  echo "=== [4/6] Lake Cache & Build ==="
  lake exe cache get || true
  lake build Challenge QLDPCEncodingBarriers Solution
else
  echo "=== [4/6] Skipping lake build (--skip-build) ==="
fi

echo "=== [5/6] Axiom Audit (#print axioms on all 12 theorems) ==="
AXIOM_OUT="$(lake env lean --stdin <<'EOF'
import Solution
#print axioms QLDPCEncodingBarriers.syndrome_inverter_dense
#print axioms QLDPCEncodingBarriers.syndrome_inverter_heavy_cols
#print axioms QLDPCEncodingBarriers.no_coord_proj_left_inverse
#print axioms QLDPCEncodingBarriers.encoding_uncertainty_capped
#print axioms QLDPCEncodingBarriers.encoding_uncertainty_uncapped
#print axioms QLDPCEncodingBarriers.encoding_uncertainty_two_cut
#print axioms QLDPCEncodingBarriers.grouped_butterfly_bottleneck
#print axioms QLDPCEncodingBarriers.grouped_butterfly_classical_bottleneck
#print axioms QLDPCEncodingBarriers.cancellation_lemma
#print axioms QLDPCEncodingBarriers.accumulate_layer_bound
#print axioms QLDPCEncodingBarriers.richardson_urbanke_gap
#print axioms QLDPCEncodingBarriers.cyclic_feedback_collapse
EOF
)"
echo "$AXIOM_OUT"
python3 - "$AXIOM_OUT" <<'PY'
import re, sys
out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
thms = [
    "QLDPCEncodingBarriers.syndrome_inverter_dense",
    "QLDPCEncodingBarriers.syndrome_inverter_heavy_cols",
    "QLDPCEncodingBarriers.no_coord_proj_left_inverse",
    "QLDPCEncodingBarriers.encoding_uncertainty_capped",
    "QLDPCEncodingBarriers.encoding_uncertainty_uncapped",
    "QLDPCEncodingBarriers.encoding_uncertainty_two_cut",
    "QLDPCEncodingBarriers.grouped_butterfly_bottleneck",
    "QLDPCEncodingBarriers.grouped_butterfly_classical_bottleneck",
    "QLDPCEncodingBarriers.cancellation_lemma",
    "QLDPCEncodingBarriers.accumulate_layer_bound",
    "QLDPCEncodingBarriers.richardson_urbanke_gap",
    "QLDPCEncodingBarriers.cyclic_feedback_collapse",
]
for t in thms:
    m_none = re.search(rf"'{re.escape(t)}' does not depend on any axioms", out)
    m_list = re.search(rf"'{re.escape(t)}' depends on axioms: \[([^\]]*)\]", out)
    if m_none:
        continue
    if not m_list:
        print(f"FAIL: missing axiom line for {t}", file=sys.stderr)
        sys.exit(1)
    used = {x.strip() for x in m_list.group(1).split(",") if x.strip()}
    if not used.issubset(allowed):
        print(f"FAIL: unexpected axioms for {t}: {sorted(used)}", file=sys.stderr)
        sys.exit(1)
print("PASS: All 12 theorems depend strictly on subsets of [propext, Classical.choice, Quot.sound].")
PY

echo "=== [6/6] Independent Kernel Checkers ==="
if [ "$SKIP_LEANCHECKER" -eq 0 ]; then
  if command -v leanchecker >/dev/null 2>&1 || lake env sh -c 'command -v leanchecker' >/dev/null 2>&1; then
    echo "Running leanchecker --fresh QLDPCEncodingBarriers..."
    lake env leanchecker --fresh QLDPCEncodingBarriers
  elif command -v lean4checker >/dev/null 2>&1 || lake env sh -c 'command -v lean4checker' >/dev/null 2>&1; then
    echo "Running lean4checker --fresh QLDPCEncodingBarriers..."
    lake env lean4checker --fresh QLDPCEncodingBarriers
  else
    echo "INFO: leanchecker / lean4checker not on PATH; skipping C++ replay."
  fi
else
  echo "INFO: skipping leanchecker (--skip-leanchecker)."
fi

if [ "$SKIP_NANODA" -eq 0 ]; then
  if (command -v leanexport >/dev/null 2>&1 || lake env sh -c 'command -v leanexport' >/dev/null 2>&1) && \
     (command -v nanoda_bin >/dev/null 2>&1 || lake env sh -c 'command -v nanoda_bin' >/dev/null 2>&1); then
    TMP_EXPORT="$(mktemp "${TMPDIR:-/tmp}/qldpc_barriers.XXXXXX.export")"
    TMP_CFG="$(mktemp "${TMPDIR:-/tmp}/qldpc_barriers_nanoda.XXXXXX.json")"
    trap 'rm -f "$TMP_EXPORT" "$TMP_CFG"' EXIT
    echo "Exporting QLDPCEncodingBarriers target theorems via leanexport..."
    lake env leanexport QLDPCEncodingBarriers -- \
      QLDPCEncodingBarriers.syndrome_inverter_dense \
      QLDPCEncodingBarriers.syndrome_inverter_heavy_cols \
      QLDPCEncodingBarriers.no_coord_proj_left_inverse \
      QLDPCEncodingBarriers.encoding_uncertainty_capped \
      QLDPCEncodingBarriers.encoding_uncertainty_uncapped \
      QLDPCEncodingBarriers.encoding_uncertainty_two_cut \
      QLDPCEncodingBarriers.grouped_butterfly_bottleneck \
      QLDPCEncodingBarriers.grouped_butterfly_classical_bottleneck \
      QLDPCEncodingBarriers.cancellation_lemma \
      QLDPCEncodingBarriers.accumulate_layer_bound \
      QLDPCEncodingBarriers.richardson_urbanke_gap \
      QLDPCEncodingBarriers.cyclic_feedback_collapse > "$TMP_EXPORT"
    cat > "$TMP_CFG" <<EOF
{
  "export_file_path": "$TMP_EXPORT",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
EOF
    echo "Running nanoda_bin (strict standard axioms only)..."
    lake env nanoda_bin "$TMP_CFG"
  elif [ "$REQUIRE_NANODA" -eq 1 ]; then
    echo "ERROR: leanexport or nanoda_bin unavailable (--require-nanoda)." >&2
    exit 1
  else
    echo "INFO: leanexport / nanoda_bin not on PATH; skipping Rust nanoda replay."
  fi
else
  echo "INFO: skipping Rust nanoda (--skip-external)."
fi

echo "=== ALL VERIFICATION CHECKS PASSED ==="
