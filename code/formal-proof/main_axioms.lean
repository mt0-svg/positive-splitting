import PositiveSplitting.Solution

-- The axioms of the delivered theorems (those of config.json at least). Run from the package root:
-- lake env lean code/formal-proof/main_axioms.lean

#print axioms PositiveSplitting.positive_splitting
#print axioms PositiveSplitting.sector_splitting
#print axioms PositiveSplitting.flow_sector_splitting
#print axioms PositiveSplitting.flow_positive_splitting
#print axioms PositiveSplitting.IsLocalFlow.unique
#print axioms PositiveSplitting.exists_isLocalFlow
