import FortyTwoI.Partition

#check FortyTwoI.Partition.RhStatement
#check FortyTwoI.Partition.RiemannZetaZerosOnLine
#check RiemannHypothesis

namespace FortyTwoI.CheckPartition

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem partition_receipt : True := by
  have _ := @FortyTwoI.Partition.zero_locus_partition
  have _ := @FortyTwoI.Partition.rhStatement_iff_mathlib
  have _ := @FortyTwoI.Partition.zerosOnLine_iff_mathlib
  have _ := @FortyTwoI.Partition.h_bridge_iff_rhStatement
  have _ := @FortyTwoI.Partition.h_bridge_iff_zeros_on_line
  have _ := @FortyTwoI.Partition.partition_layer
  trivial

end FortyTwoI.CheckPartition

#print axioms FortyTwoI.CheckPartition.partition_receipt
