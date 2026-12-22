import Kernel.Proofs.UserImageRunMapHugeLive
import Kernel.Proofs.SlotModelSelected
import Kernel.Proofs.HighCertBook

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Selected
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserAlloc (cursor2M)
open Kernel.Proofs.Direct.UserImage (hugePages)
open Kernel.Proofs.Direct.SlotModel.UserImage (MappedCall mapHugeCost mapHugeJournal HugeLive)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
variable {b c : PlatformState} {s t : Fin 16} {i : Nat} {ret : Addr}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {I : Resume.Post}

theorem after_huge (sel : Selected w e t b)
    (path : Span e sig (HighCert.KernelSecure D J w e sig) k b j c)
    (ready : Ready w e c) (state : KernelState c) (kept : Kept b c) (data : DataKept b c)
    (back : Direct.HighCert.Backing b.cpu.external c.cpu.external)
    (post : HugeLive w s i ret (view b) (view c)) : Selected w e t c := by
  have desc : Frame (DescriptorTables c6iMetalLayout).contains b.cpu.external c.cpu.external := by
    apply Frame.mono (HighCert.KernelSecure.tables path)
    intro p hp
    change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069 at hp
    unfold Descriptors.Area
    omega
  have mem := sel.memory
  exact ⟨ready,state,sel.system.transfer kept.regs,post.image,kept.root.trans sel.root,
    ⟨mem.holes.slot kept.tables,mem.installed.frame desc,
      fun p hp => back _ (mem.trap p hp),ready.backed,
      fun u p hp => back _ (mem.slots u p hp)⟩,by rw [data.debugctl]; exact sel.off⟩

end Kernel.Proofs.Direct.SlotModel.Selected
