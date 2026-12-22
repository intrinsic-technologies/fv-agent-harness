import Kernel.Proofs.SysTransitionReadTrapSlot

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {x : View} {s ret d : Addr} {i : Nat}

theorem public_scratchTameS (hw : valid w) (src : Source w x i) (st : Stack s)
    (pc : x.pc = 0x203380) (sp : x.regs[4] = s+72)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i)
    (low : ret.toNat < 2^30) (target : memLoad x.ram (s+72) 64 = ret)
    (ptr : x.regs[2] = d) (start : 0x629300 ≤ d.toNat)
    (stop : d.toNat + x.regs[1].toNat ≤ 0x62a980) (back : Present x.ram)
    (kfree : ∀ p, K p → ¬ StackCopy.KStack p)
    (kAway : ∀ j, j < length x i → ¬ K (d + bump j)) :
    HighCert.ATrackS w C K D J (cost x i) x (Post x i s ret d) := by
  have len := length_request x i
  have area : Inside Workspace d (length x i) :=
    ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩
  exact StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.public_readTameP
    hw src st pc sp arg low target
    (fun _ => ⟨Destination.scratch st ptr start stop back,Stores.low area⟩) kfree kAway (by omega)

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
