import FortyTwoI.Basic
import FortyTwoI.Analytic

#check FortyTwoI.Analytic.riemann_invariance_42i

namespace FortyTwoI.Check

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem check_receipt : True := by
  have _ := @FortyTwoI.Analytic.riemann_invariance_42i
  have _ := @FortyTwoI.multiset_does_not_determine_coherence
  have _ := @FortyTwoI.riemann_invariance_42i
  trivial

end FortyTwoI.Check

#print axioms FortyTwoI.Check.check_receipt
