import Kernel.Proofs.DmaRunSafeAdmin
import Kernel.Proofs.FlowCertDmaCommand
import Kernel.Proofs.FlowCertFeature
import Kernel.Proofs.FlowCertQueueWire

namespace Kernel.Proofs.Direct.NicExec.Admin
open NicAdmin FlowCert DmaRun
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def request : Nat → ByteArray
  | 2 => getGroupsBytes
  | 3 => setGroupsBytes
  | 4 => setMtuBytes
  | 5 => txCqBytes
  | 6 => txSqBytes
  | 7 => rxCqBytes
  | 8 => rxSqBytes
  | _ => queueBytes

private theorem notSet {cmd : ByteArray} {op : Nat}
    (opcode : field cmd 2 1 = op) (other : op ≠ 9) : SafeCommand cmd :=
  ⟨fun h _ => (other (opcode.symm.trans h)).elim,
   fun h _ => (other (opcode.symm.trans h)).elim⟩

private theorem noTable {cmd : ByteArray} {id : Nat} (fid : field cmd 17 1 = id)
    (host : id ≠ 28) (rss : id ≠ 12) : SafeCommand cmd :=
  ⟨fun _ h => (host (fid.symm.trans h)).elim, fun _ h => (rss (fid.symm.trans h)).elim⟩

theorem safeRequest {h : Nat} (lo : 2 ≤ h) (hi : h < 10) : SafeCommand (wire h (request h)) := by
  have heads : h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 := by omega
  rcases heads with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact notSet getGroupsFields.2.2.1 (by decide)
  · exact noTable setGroupsFields.2.2.2.2.1 (by decide) (by decide)
  · exact noTable setMtuFields.2.2.2.2.1 (by decide) (by decide)
  · exact notSet txCqFields.2.2.1 (by decide)
  · exact notSet txSqFields.2.2.1 (by decide)
  · exact notSet rxCqFields.2.2.1 (by decide)
  · exact notSet rxSqFields.2.2.1 (by decide)
  · refine ⟨?_,fun _ _ => queueFields.2.1⟩
    intro _ host
    exact absurd (queueHeader.2.2.2.2.1.symm.trans host) (by decide)

end Kernel.Proofs.Direct.NicExec.Admin
