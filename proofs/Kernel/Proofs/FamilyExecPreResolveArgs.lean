import Kernel.Proofs.FamilyExecPreResolveCall
import Kernel.Proofs.FsRunResolvePost

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure ResolveArgs (y : View) : Prop where
  sp : y.regs[4] = 0x123fdb0 + 184
  stack : FsRun.Resolve.Stack 0x123fdb0
  target : memLoad y.ram (0x123fdb0 + 184) 64 = 0x205039
  buf : FsRun.Resolve.Buffer y.regs[2]
  name : FsRun.Resolve.NameBuf y.regs[9]
  sep : Separate y.regs[2] 256 y.regs[9] 61
  out : FsRun.Resolve.Outputs y 0x123fdb0
  low : (0x205039 : Addr).toNat < 2^30

theorem resolveArgs {rs : Direct.ProcessRun.Regs} {m : Ram} {y : View}
    (h : AtResolveUser rs m y) : ResolveArgs y := by
  refine ⟨by rw [h.sp]; decide,⟨by decide,by decide⟩,?_,?_,?_,?_,?_,by decide⟩
  · rw [h.ram]
    unfold resolveFrame
    direct_readback [h.sp]
  · rw [h.buf]
    unfold FsRun.Resolve.Buffer
    decide
  · rw [h.name]
    unfold FsRun.Resolve.NameBuf
    decide
  · rw [h.buf,h.name]
    decide
  · refine ⟨?_,?_,?_,?_,?_⟩
    all_goals simp only [h.dir,h.ino]
    all_goals decide

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
