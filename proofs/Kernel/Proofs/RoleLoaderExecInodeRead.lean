import Kernel.Proofs.RoleLoaderExecInodeCopy
import Kernel.Proofs.FamilyVectorIOLoop

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {s done start d count : Addr} {n : Nat} {z t u : View}

theorem inodeReturn (c : InodeCall i s done d start count n z t)
    (post : SlotModel.FsRun.Read.Post t n (s-192) 0x20644b d u) (ax : u.regs[0] = t.regs[1]) :
    Cert 6 u (fun v => CopyHead i s (done+count) v ∧ v.ram = u.ram) := by
  have sp : u.regs[4] = s-112 := by rw [post.sp]; bv_omega
  have bx : u.regs[3] = count := (post.regs 3 (by decide) (by decide)).trans c.bytes
  have bp : u.regs[5] = s := (post.regs 5 (by decide) (by decide)).trans c.bp
  have r12 : u.regs[12] = Transport.proc .pinned i := (post.regs 12 (by decide) (by decide)).trans c.proc
  have r15 : u.regs[15] = done := (post.regs 15 (by decide) (by decide)).trans c.progress
  have eq : u.regs[0] = u.regs[3] := (ax.trans c.len).trans bx.symm
  apply Cert.atPc post.pc
  reg_step ip20644b with [Form.cmp64,eq]
  direct_jcc32 ip20644e to 0x206399 else 0x206454
  refine Cert.atPc (pc := 0x206399) ?_ ?_
  · simp [SlotModel.VectorIO.cmp_z4]
  apply stepBack
  exact ⟨⟨⟨sp,bp,r12⟩,r15⟩,rfl,bx⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
