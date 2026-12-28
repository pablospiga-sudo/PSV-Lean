import PSV

-- The mathematical statement, including the groups acting on a labelled star.
#print PSV.Preserves
#print PSV.starHom
#print PSV.Locally
#print PSV.GraphRestrictive
#print PSV.Normalizes
#print PSV.Transitive
#print PSV.Semiregular
#print PSV.Semiprimitive
#print PSV.Relative

-- Theorem 1.1 and the two directions.
#print PSV.Conjecture
#check PSV.conjecture
#check PSV.sufficiency
#check PSV.necessity
#print PSV.Converse.Witness
#check PSV.section_twelve

-- Corollary 1.2 and Theorem 1.3, in the order of the paper.
#check PSV.Paper.weiss_praeger
#check PSV.Paper.relative
#print PSV.LocalPair
#print PSV.RelativeBound
#check PSV.relative_bound
#print axioms PSV.conjecture
#print axioms PSV.Paper.weiss_praeger
#print axioms PSV.Paper.relative
#print axioms PSV.relative_bound
#print axioms PSV.necessity
