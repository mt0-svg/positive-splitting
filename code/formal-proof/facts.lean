import Lean
import PositiveSplitting.Solution

/-! For the badges of ci.yml: the hypotheses of the main theorem on two operators, whose statement sets no condition
(its binders whose type is a proposition), and the axioms used by the theorems of config.json and config-stages.json. The conditions of the others are those of the
paper: a positive slope or angle for the sector, the order and the number of operators, a complete space, analytic
vector fields and their local flows. Run with `lake env lean code/formal-proof/facts.lean`. -/

open Lean Meta in
#eval show MetaM Unit from do
  let mut hyps := 0
  let mut axs : Array Name := #[]
  for n in [``PositiveSplitting.positive_splitting] do
    let c ← getConstInfo n
    hyps := hyps + (← forallTelescope c.type fun xs _ =>
      xs.foldlM (fun k x => do return if ← isProp (← inferType x) then k + 1 else k) 0)
  for n in [``PositiveSplitting.positive_splitting, ``PositiveSplitting.sector_splitting,
      ``PositiveSplitting.flow_sector_splitting, ``PositiveSplitting.flow_positive_splitting,
      ``PositiveSplitting.IsLocalFlow.unique, ``PositiveSplitting.exists_isLocalFlow,
      ``PositiveSplitting.sector_iff_arg, ``PositiveSplitting.stages_lower, ``PositiveSplitting.stages_lower_arg,
      ``PositiveSplitting.stages_lower_two, ``PositiveSplitting.stages_liminf_two, ``PositiveSplitting.stages_upper,
      ``PositiveSplitting.stages_upper_eps, ``PositiveSplitting.stages_upper_lim,
      ``PositiveSplitting.stages_upper_every, ``PositiveSplitting.stages_liminf_two_arg,
      ``PositiveSplitting.stages_upper_every_arg, ``PositiveSplitting.stages_upper_lim_arg,
      ``PositiveSplitting.integral_sq_le_of_moments, ``PositiveSplitting.integral_sq_attained,
      ``PositiveSplitting.stages_liminf_kappa, ``PositiveSplitting.stages_liminf_kappa_arg,
      ``PositiveSplitting.stages_upper_kappa, ``PositiveSplitting.stages_upper_kappa_arg,
      ``PositiveSplitting.stages_kappa_arg] do
    for a in ← collectAxioms n do
      unless axs.contains a do axs := axs.push a
  IO.println s!"hypotheses {hyps}"
  IO.println s!"axioms {axs.size}"
  IO.println s!"sorryAx {axs.contains ``sorryAx}"
