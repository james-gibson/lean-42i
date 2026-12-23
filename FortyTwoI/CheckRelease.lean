import FortyTwoI.CheckLedgerBridge
import FortyTwoI.CheckPadic
import FortyTwoI.CheckTensorWeb
import FortyTwoI.CheckThetaBridge
import FortyTwoI.CheckWobbleBridge
import FortyTwoI.CheckWobbleChain
import FortyTwoI.CheckWobbleWavePipeline

namespace FortyTwoI

/-- One receipt for the release: the seven component receipts. Its axiom line is
    evidence for everything they cover, transitively, so one ledger roll-up can
    stand for the checked core. -/
theorem release_receipt : True := by
  have _ := @FortyTwoI.CheckLedgerBridge.ledger_bridge_receipt
  have _ := @FortyTwoI.CheckPadic.padic_receipt
  have _ := @FortyTwoI.CheckTensorWeb.tensor_web_receipt
  have _ := @FortyTwoI.CheckThetaBridge.theta_bridge_receipt
  have _ := @FortyTwoI.CheckWobbleBridge.bridge_receipt
  have _ := @FortyTwoI.CheckWobbleChain.wobble_chain_receipt
  have _ := @FortyTwoI.CheckWobbleWavePipeline.wave_pipeline_receipt
  trivial

end FortyTwoI

#print axioms FortyTwoI.release_receipt
