#!/usr/bin/env bash
# Clean, pinned local proof and declaration audit.
set -euo pipefail
cd "$(dirname "$0")/.."
command -v lake >/dev/null
python3 scripts/check_lean_module_graph.py
python3 scripts/check_project_source_integrity.py
python3 -m unittest discover -s scripts -p 'test_*.py'
mkdir -p proof-audit
lake build RamseySpace
for check in CheckFirstApplication CheckPublishedEllentuck CheckAbstractRamsey \
  CheckFiniteColouring CheckEquivTransport CheckProperPrefixTransport \
  CheckNeighborhoodProjection CheckApproximationProjection CheckPublicAPI; do
  lake env lean "scripts/${check}.lean" > "proof-audit/${check}.log" 2>&1 || {
    cat "proof-audit/${check}.log"; exit 1;
  }
  python3 scripts/check_axiom_report.py "scripts/${check}.lean" "proof-audit/${check}.log"
done
lake env lean scripts/AuditExportedDeclarations.lean > proof-audit/exported-declarations.log 2>&1 || {
  cat proof-audit/exported-declarations.log; exit 1;
}
cat proof-audit/exported-declarations.log
printf 'PASS: full Ramsey-space build and audit.\n'
