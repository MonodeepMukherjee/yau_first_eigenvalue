import YauFirstEigenvalue.Inequalities.ZengAudit
import YauFirstEigenvalue.CliffordSpectrum
-- Axiom audit for the headline results. Expected: only Lean's standard
-- [propext, Classical.choice, Quot.sound]; no sorryAx, no custom axioms.
open YauFirstEigenvalue
#print axioms ZengAudit.not_zengInference
#print axioms ZengAudit.rayleigh_limit_upper
#print axioms ZengAudit.zeng_argument_overclaims_on_equator
#print axioms Clifford.yau_clifford
