import Kernel.Proofs.NicAdminGetcwdEpilogue

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

structure GetcwdRootAt (rs : Direct.ProcessRun.Regs) (y : View) : Prop where
  pc : y.pc = 0x205b90
  sp : y.regs[4] = 0x123fea8
  len : y.regs[1] = 2
  src : y.regs[2] = 0x6293fe
  count : y.regs[13] = 2
  user : y.regs[6] = rs[6]
  proc : y.regs[7] = rs[7]
  fetch : memLoad y.ram 0x123fea8 64 = 0x204ff2
  saves : GetcwdSaves rs y.ram

theorem GetcwdSaves.frame {rs : Direct.ProcessRun.Regs} {m n : Ram} (h : GetcwdSaves rs m)
    (fr : Frame Inputs m n) : GetcwdSaves rs n :=
  ⟨(fr.load (by direct_bounds)).trans h.bx,(fr.load (by direct_bounds)).trans h.r12,
    (fr.load (by direct_bounds)).trans h.r13,(fr.load (by direct_bounds)).trans h.r14,
    (fr.load (by direct_bounds)).trans h.r15,(fr.load (by direct_bounds)).trans h.bp,
    (fr.load (by direct_bounds)).trans h.ret⟩

theorem GetcwdRootCall.at {rs : Direct.ProcessRun.Regs} {m : Ram} {y v : View}
    (h : GetcwdRootCall rs m y) (ret : memLoad m 0x123ff18 64 = 0x200cae) (mt : Matches y v) :
    GetcwdRootAt rs v := by
  have r (t : Nat) (ht : t < 32) : v.regs[t] = y.regs[t] := by rw [mt.regs]
  refine ⟨mt.pc.trans h.pc,(r 4 (by decide)).trans h.sp,(r 1 (by decide)).trans h.len,
    (r 2 (by decide)).trans h.src,(r 13 (by decide)).trans h.count,(r 6 (by decide)).trans h.user,
    (r 7 (by decide)).trans h.proc,?_,?_⟩
  · rw [mt.mem.load (by direct_bounds),h.mem]
    exact word64_at _ _ _
  · exact (h.mem ▸ rootCallSaves rs m ret).frame mt.mem

end Kernel.Proofs.Direct.SlotModel.ProcessRun
