import FortyTwoI.LedgerBridge

/-- One receipt for the ledger-bridge layer: every checked theorem is used
    here, so a single axiom inspection covers the file. -/
theorem ledger_bridge_receipt : True := by
  have _ := @FortyTwoI.LedgerBridge.nontrivialZetaZero_iff
  have _ := @FortyTwoI.LedgerBridge.H_cal_closed
  have _ := @FortyTwoI.LedgerBridge.h_pos_sign_closed
  have _ := @FortyTwoI.LedgerBridge.h_zero_symmetry
  have _ := @FortyTwoI.LedgerBridge.ledger_target_discharged
  have _ := @FortyTwoI.LedgerBridge.H_bridge_iff_analytic
  trivial

#print axioms ledger_bridge_receipt
#check FortyTwoI.LedgerBridge.NontrivialZetaZero
#check FortyTwoI.LedgerBridge.H_zero_symmetry
#check FortyTwoI.LedgerBridge.H_bridge
