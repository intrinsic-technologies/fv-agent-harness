import Kernel.Proofs.DmaRunPollEarly
import Kernel.Proofs.DmaRunSafeAdmin

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open NicAdmin (wire earlyWire)
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192

private theorem safeGet {cmd : ByteArray} (op : field cmd 2 1 = 8) : SafeCommand cmd := by
  have ne : field cmd 2 1 ≠ 9 := by rw [op]; decide
  exact ⟨fun bad => (ne bad).elim,fun bad => (ne bad).elim⟩

theorem SafeCommand.early (h : Nat) : SafeCommand (earlyWire h) := by
  match h with
  | 0 =>
    change SafeCommand (wire 0 FlowCert.hostBytes)
    refine ⟨fun _ _ => FlowCert.hostAddress,?_⟩
    intro _ rss
    rw [FlowCert.hostHeader.2.2.2.2.1] at rss
    contradiction
  | 1 => exact safeGet FlowCert.attributeHeader.2.2.1
  | _+2 => exact safeGet FlowCert.getGroupsFields.2.2.1

theorem EarlyPoll.safeAdmin {cfg : Ena.Config} {d : Ena.Device} {m : Ram}
    (p : EarlyPoll cfg d m) : SafeAdmin d m := by
  intro tail hit
  obtain ⟨bound,bytes⟩ := p.pending (by simp [hit])
  refine ⟨?_,_,bytes.read (by omega),SafeCommand.early _⟩
  rw [p.single tail hit]
  have small : d.adminHead + 1 < 65536 := by omega
  have delta : (d.adminHead+1+65536-d.adminHead%65536)%65536 = 1 := by omega
  simp [advance,guard,small,delta]

end Kernel.Proofs.Direct.DmaRun
