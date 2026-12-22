import Kernel.Proofs.FamilyWait4JoinSlot
import Kernel.Proofs.SlotStackBulk
import Kernel.Proofs.SlotStackReject
import Kernel.Proofs.SysTransitionReadsMemory

namespace Kernel.Proofs.Direct.SlotModel.FamilyWait4
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {S : Addr} {k : Nat} {i : Fin 16} {w z : View}

theorem copyRequest {m : Ram} (stack : Direct.FamilyWait4.Stack S)
    (atc : Direct.FamilyWait4.AtCopy S k w z)
    (proc : w.regs[12] = Transport.proc KernelLinkMap.pinned i)
    (layout : Direct.UserMap.LayoutWords z.ram) (fr : Frame (SlotInit.pages i) m z.ram) :
    SlotModel.UserCopy.Bulk.Request m true i w.regs[15] 4 (S - 168) 0x201ccc z := by
  have ram := atc.ram
  rcases stack with rfl | rfl | rfl <;>
  · refine ⟨⟨?_,?_,stackWs (by decide) (by decide),?_,by decide⟩,atc.di.trans proc,?_,atc.cx,
      layout,fr,by decide,by decide⟩
    · rw [atc.pc]; rfl
    · rw [atc.sp]; decide
    · rw [ram]
      simp (disch := decide +kernel) only [BitVec.reduceSub,BitVec.reduceAdd,read_back]
    · simp [Direct.UserCopy.Bulk.user,atc.si]

end Kernel.Proofs.Direct.SlotModel.FamilyWait4
