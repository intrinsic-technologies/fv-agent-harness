import Kernel.Proofs.FlowCertDmaCommand
import Kernel.Proofs.FlowCertAdminScheduled
import Kernel.Proofs.FlowCertQueuePayload
import Kernel.Proofs.NicAdminWire

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open NicAdmin
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
variable {head : Nat} {src : Addr} {cmd : ByteArray}

theorem AttributeEntry.command (h : AttributeEntry w e b c) (j : Nat) (hj : j < 64) :
    peek c.cpu.external ((view c).reg 7 + BitVec.ofNat 64 j) = some attributeBytesArray[j]! := by
  have di : (view c).reg 7 = BitVec.ofNat 64 0x123ff18 := h.rdi
  rw [di,attributeBytesArray,tabulateGet _ hj,← BitVec.ofNat_add]
  exact h.cmd j hj

theorem QueueEntry.command (h : QueueEntry w e b c) (j : Nat) (hj : j < 64) :
    peek c.cpu.external ((view c).reg 7 + BitVec.ofNat 64 j) = some queueBytes[j]! := by
  have di : (view c).reg 7 = BitVec.ofNat 64 0x123fe30 := h.rdi
  rw [di,queueBytes,tabulateGet _ hj,← BitVec.ofNat_add]
  exact h.cmd j hj

theorem AdminCopied.publish (h : AdminCopied w e src head b c) (hh : head < 32)
    (id : BusMemory.ValueAt b.cpu.external (Tx.adminSqEntryAddr head) (BitVec.ofNat 16 head))
    (opcode : peek b.cpu.external (Tx.adminSqEntryAddr head + 2) = some cmd[2]!)
    (body : ∀ j, 4 ≤ j → j < 64 →
      peek b.cpu.external (src + BitVec.ofNat 64 j) = some cmd[j]!) :
    AqBytes (memStore c.cpu.external (Tx.adminSqEntryAddr head + 3) (cmd[3]! ||| 1).toBitVec)
      head (wire head cmd) :=
  submit_owner hh cmd (fun j hj => (h.header j (by omega)).trans (id j hj))
    ((h.header 2 (by decide)).trans opcode) fun j lo hi =>
      (h.copy j lo hi).trans (body j lo hi)

end Kernel.Proofs.Direct.FlowCert
