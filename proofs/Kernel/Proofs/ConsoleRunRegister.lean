import Kernel.Proofs.ConsoleRunCall
import Kernel.Proofs.PrepCertExtra
import X86Proofs.Core.BvKernel.Tactic

namespace Kernel.Proofs.Direct.Console.Wait
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem ip20a493 : Site 0x20a493 (PrepCert.Form.xor32X 0x45 0xc0) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a4a4 : Site 0x20a4a4 (PrepCert.Form.move32X 0x45 0xd1) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

variable {x : View} {pc ret : Addr} {mask status : UInt8}

structure LoopAt (n : Nat) (mask : UInt8) (x : View) : Prop where
  ip : x.pc = 0x20a4a0
  count : x.regs[1] = bump n
  port : x.regs[2] = statusPort
  one : x.regs[6] = 1
  arg : x.regs[7].setWidth 8 = mask.toBitVec
  zero : x.regs[8] = 0

theorem clear (ip : x.pc = 0x20a493) :
    NicExec.GuardCert 2 x (fun y => y.pc = 0x20a4a0 ∧ y.regs[8] = 0 ∧
      KeepsRegs [8] x.regs y.regs ∧ y.ram = x.ram) := by
  apply NicExec.GuardCert.atPc ip
  guard_step ip20a493 with [PrepCert.Form.xor32X]
  console_read ip20a496
  refine .done ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

theorem start (call : Call pc ret) (ip : x.pc = pc) (sp : x.regs[4] = 0x123fd40)
    (arg : x.regs[7].setWidth 8 = mask.toBitVec) :
    NicExec.GuardCert 8 x (fun y => LoopAt 200000 mask y ∧ y.regs[4] = 0x123fd30 ∧
      KeepsRegs [1,2,4,5,6,8] x.regs y.regs ∧ y.ram = save x.ram ret x.regs[5]) := by
  refine (enter call ip sp).bind (m := 2) ?_
  intro a ha
  refine (clear ha.ip).weaken ?_
  rintro b ⟨pc',zero,regs,ram⟩
  refine ⟨⟨pc',?_,?_,?_,?_,zero⟩,?_,?_,ram.trans ha.ram⟩
  · exact (regs 1 (by decide) (by decide)).trans ha.count
  · exact (regs 2 (by decide) (by decide)).trans ha.port
  · exact (regs 6 (by decide) (by decide)).trans ha.one
  · rw [regs 7 (by decide) (by decide),ha.keep 7 (by decide) (by decide),arg]
  · exact (regs 4 (by decide) (by decide)).trans ha.sp
  · exact (ha.keep.mono (by simp)).trans (regs.mono (by simp))

theorem moved (x : BitVec 8) :
    (((x.setWidth 64).setWidth 32).setWidth 64).setWidth 8 = x := by
  bv_kernel

theorem copy (ip : x.pc = 0x20a4a4) (sample : x.regs[10] = status.toBitVec.setWidth 64) :
    NicExec.GuardCert 1 x (fun y => y.pc = 0x20a4a7 ∧ y.regs[9].setWidth 8 = status.toBitVec ∧
      y.regs[10].setWidth 8 = status.toBitVec ∧ KeepsRegs [9] x.regs y.regs ∧ y.ram = x.ram) := by
  apply NicExec.GuardCert.atPc ip
  guard_step ip20a4a4 with [PrepCert.Form.move32X]
  refine .done ⟨rfl,?_,?_,?_,rfl⟩
  · simp only [Vector.getElem_set_self,sample]
    exact moved _
  · simp [sample]
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

end Kernel.Proofs.Direct.Console.Wait
