import Kernel.Proofs.Chunks
import Harness.Spec.Platform.BusChunks
import X86Proofs.Lift.Literal
import Harness.Proofs.FamilyChoice

namespace JobChannel.HTTPS.Agent.Low
open Kernel.Proofs.Direct

def indexedBytes (p : Word) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => pinnedByte (0x1000 + (p.toNat - 0x200000 + i)))

theorem bytes_indexed (p : Word) (n : Nat) : bytes p n = indexedBytes p n := by
  have agree : octet = pinnedByte := funext fun i =>
    (octet_eq i).symm.trans (pinnedByte_eq i)
  unfold bytes indexedBytes
  rw [agree]

namespace IndexedSlices
scoped macro (priority := high) "kernel_rfl" : tactic =>
  `(tactic| (apply (bytes_indexed _ _).trans; kernel_rfl))
end IndexedSlices
end JobChannel.HTTPS.Agent.Low
