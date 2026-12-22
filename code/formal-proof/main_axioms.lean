import PositiveSplitting.Solution

-- The axioms of the delivered theorems (those of config.json and config-stages.json at least). Run from the package root:
-- lake env lean code/formal-proof/main_axioms.lean

#print axioms PositiveSplitting.positive_splitting
#print axioms PositiveSplitting.sector_splitting
#print axioms PositiveSplitting.flow_sector_splitting
#print axioms PositiveSplitting.flow_positive_splitting
#print axioms PositiveSplitting.IsLocalFlow.unique
#print axioms PositiveSplitting.exists_isLocalFlow
#print axioms PositiveSplitting.sector_iff_arg
#print axioms PositiveSplitting.stages_lower
#print axioms PositiveSplitting.stages_lower_arg
#print axioms PositiveSplitting.stages_lower_two
#print axioms PositiveSplitting.stages_liminf_two
#print axioms PositiveSplitting.stages_upper
#print axioms PositiveSplitting.stages_upper_eps
#print axioms PositiveSplitting.stages_upper_lim
#print axioms PositiveSplitting.stages_upper_every
#print axioms PositiveSplitting.stages_liminf_two_arg
#print axioms PositiveSplitting.stages_upper_every_arg
#print axioms PositiveSplitting.stages_upper_lim_arg
#print axioms PositiveSplitting.integral_sq_le_of_moments
#print axioms PositiveSplitting.integral_sq_attained
#print axioms PositiveSplitting.stages_liminf_kappa
#print axioms PositiveSplitting.stages_liminf_kappa_arg
#print axioms PositiveSplitting.stages_upper_kappa
#print axioms PositiveSplitting.stages_upper_kappa_arg
#print axioms PositiveSplitting.stages_kappa_arg
