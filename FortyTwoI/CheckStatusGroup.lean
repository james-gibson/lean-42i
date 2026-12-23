import FortyTwoI.StatusGroup

#check FortyTwoI.StatusGroup.claim_plane_status_group

namespace FortyTwoI.CheckStatusGroup

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem status_group_receipt : True := by
  have _ := @FortyTwoI.StatusGroup.claim_plane_status_group
  trivial

end FortyTwoI.CheckStatusGroup

#print axioms FortyTwoI.CheckStatusGroup.status_group_receipt
