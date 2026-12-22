#!/usr/bin/env bash
# Run the checks of this repository. This is the only script you need for that.
#
#   bash scripts/check.sh sources               # seconds; needs Python 3 and llvm-objdump, no Lean build
#   bash scripts/check.sh build                 # builds everything and prints the axioms; no comparator
#   bash scripts/check.sh proofs                # `build`, then compares all ten theorems
#   bash scripts/check.sh comparator [kernel|harness]  # compare all ten (or selected) proofs with Lean and Nanoda
#
# `sources` checks that the Lean files generated from the kernel image are up to date and that the
#   program bytes in the Lean files have the pinned hashes.
# `build` builds both libraries and prints the axioms each theorem depends on. It reuses whatever
#   Lake has already built.
# `proofs` runs `build`, then compares all ten kernel and harness statements with Lean and Nanoda.
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
# Challenge and solution declare the same names. Only the solutions belong in the audit.
MODULES=(Kernel.Spec Kernel.Proofs Harness.Spec Harness.Proofs)

step() { echo "== $1"; shift; "$@"; }
in_proofs() (cd proofs && "$@")

sources() {
  step "generated files" python3 scripts/gen-pinned-kernel.py --check
  step "harness embedded images" python3 harness-checks/check_images.py
}

lake_build() (
  log=$(mktemp)
  trap 'rm -f "$log"' EXIT
  in_proofs lake build +Kernel.Statements +Harness.Statements "${MODULES[@]/#/+}" 2>&1 | tee "$log" || return $?
  if grep -E '^warning: .*(Kernel|Harness)[./](Spec|Statements|Proofs)' "$log"; then
    echo "the build printed warnings" >&2; return 1
  fi
)

axioms() {
  local out
  out=$(in_proofs lake env lean --stdin <<'LEAN'
import Kernel.Proofs
#print axioms Kernel.Proofs.Internal.pinnedEgressAndBootPolicy
#print axioms Kernel.Proofs.Internal.pinnedConfinementAndBootPreparation
#print axioms Kernel.Proofs.Internal.pinnedIngressAndInterruptSafety
#print axioms Kernel.Proofs.Internal.pinnedBootPremises
#print axioms Kernel.Proofs.Guarantees.everyDestination
#print axioms Kernel.Statements.fullGuarantees
#print axioms Kernel.Proofs.Guarantees.acceptedImage
#print axioms Kernel.Proofs.PremiseCheck.configuredPremises
#print axioms Kernel.Statements.fullGuaranteePremisesInhabited
#print axioms Kernel.Statements.egressGuarantee
#print axioms Kernel.Statements.confinementGuarantee
#print axioms Kernel.Proofs.CoveredRun.tokenFileIsolated
#print axioms Kernel.Statements.ingressGuarantee
#print axioms Kernel.Statements.pinnedBootReachesUserMode
LEAN
  )
  echo "$out"
  [ "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' <<<"$out")" = 14 ]
}

harness_axioms() {
  local out
  out=$(in_proofs lake env lean --stdin <<'LEAN'
import Harness.Proofs
#print axioms Harness.Statements.pinnedEgressGuarantee
#print axioms Harness.Statements.pinnedConfinementGuarantee
#print axioms Harness.Statements.pinnedIngressGuarantee
#print axioms Harness.Statements.pinnedBootWitness
#print axioms Harness.Proofs.acceptedImages
#print axioms Harness.Proofs.noApiTokenDescriptorRead
#print axioms Harness.Proofs.apiTokenReadDenied
#print axioms Harness.Proofs.apiTokenDescriptorsClosed
#print axioms Harness.Proofs.serviceReadsApiToken
LEAN
  )
  echo "$out"
  python3 -c 'import re, sys; s = re.sub(r"\n[ \t]+", " ", sys.stdin.read()); n = len(re.findall(r"depends on axioms: \[propext, Classical\.choice, Quot\.sound\]$", s, re.M)); sys.exit(0 if n == 9 else 1)' <<<"$out"
}

comparator() (
  cd proofs
  local -a configs=()
  case "${1:-all}" in
    all) configs=(comparator.kernel.json comparator.harness.json) ;;
    kernel) configs=(comparator.kernel.json) ;;
    harness) configs=(comparator.harness.json) ;;
    *) echo "usage: bash scripts/check.sh comparator [kernel|harness]" >&2; return 2 ;;
  esac
  if (( $# > 1 )); then
    echo "usage: bash scripts/check.sh comparator [kernel|harness]" >&2
    return 2
  fi
  ulimit -S -s 262144
  local work
  mkdir -p .lake
  work=$(mktemp -d "$PWD/.lake/nanoda.XXXXXXXX")
  trap 'rm -rf "$work"' EXIT
  bash ../scripts/build-nanoda.sh "$work"
  test -x "$work/target/release/nanoda_bin"
  local -a opts=()
  if [[ ${COMPARATOR_NO_SANDBOX:-0} == 1 ]]; then
    echo "Running on a trusted build machine without bubblewrap" >&2
    opts+=(--inadvisably-no-sandbox)
  fi
  local cfg
  for cfg in "${configs[@]}"; do
    PATH="$work/target/release:$PATH" lake comparator --config "$cfg" "${opts[@]}"
  done
)

build() {
  step "build" lake_build
  step "axioms of the public and internal theorems" axioms
  step "axioms of the harness guarantees" harness_axioms
}

proofs() {
  build
  step "comparator" comparator
}

case "${1:-}" in
  sources|build|proofs|comparator) "$1" "${@:2}"; echo "check.sh $1: OK" ;;
  *) sed -n '2,/^set /p' "$0" | sed '$d; s/^# \{0,1\}//' >&2; exit 2 ;;
esac
