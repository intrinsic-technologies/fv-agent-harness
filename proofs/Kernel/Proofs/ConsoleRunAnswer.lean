import Kernel.Proofs.ConsoleRunDecide
import Kernel.Proofs.ConsoleRunCount

namespace Kernel.Proofs.Direct.Console.Decide
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {x : View} {status mask : UInt8} {n : Nat}

def Success (status mask : UInt8) := status ≠ 0xff ∧ status &&& mask ≠ 0

structure Answer (status mask : UInt8) (x y : View) : Prop where
  result : (y.pc = 0x20a4c2 ∧ (y.regs[0] = 0 ∨ (y.regs[0] = 1 ∧ Success status mask))) ∨
    y.pc = 0x20a4bc
  keep : KeepsRegs [0,9] x.regs y.regs
  ram : y.ram = x.ram

theorem answer (ip : x.pc = 0x20a4a7) (sample : x.regs[9].setWidth 8 = status.toBitVec)
    (copy : x.regs[10].setWidth 8 = status.toBitVec)
    (arg : x.regs[7].setWidth 8 = mask.toBitVec) (one : x.regs[6] = 1) (zero : x.regs[8] = 0) :
    NicExec.GuardCert (2+(3+(if status.toBitVec = 0xff then 0 else 2))) x (Answer status mask x) := by
  refine (select ip sample arg one).bind (m := 3 + (if status.toBitVec = 0xff then 0 else 2)) ?_
  intro y hy
  have same : y.regs[10].setWidth 8 = status.toBitVec := by
    rw [hy.keep 10 (by decide) (by decide),copy]
  have z : y.regs[8] = 0 := (hy.keep 8 (by decide) (by decide)).trans zero
  refine (classify hy.pc same z).bind ?_
  intro v hv
  have keep := hy.keep.trans (hv.keep.mono (d := [0,9]) (by simp))
  have eq := hv.ram.trans hy.ram
  by_cases absent : status.toBitVec = 0xff
  · rw [ite_eq_left absent]
    exact .done ⟨.inl ⟨hv.pc.trans (ite_eq_left absent),.inl (hv.missing absent)⟩,keep,eq⟩
  rw [ite_eq_right absent]
  have bits : v.regs[9].setWidth 8 = status.toBitVec &&& mask.toBitVec := by
    rw [hv.keep 9 (by decide) (by decide),hy.masked]
  refine (dispatch (hv.pc.trans (ite_eq_right absent)) bits).weaken ?_
  rintro t ⟨pc,rs,ram⟩
  refine ⟨?_,rs.symm ▸ keep,ram.trans eq⟩
  by_cases miss : status.toBitVec &&& mask.toBitVec = 0
  · exact .inr (pc.trans (ite_eq_left miss))
  refine .inl ⟨pc.trans (ite_eq_right miss),.inr ⟨?_,?_,?_⟩⟩
  · rw [rs]
    exact hv.hit absent (hy.hit miss)
  · rintro rfl
    exact absent rfl
  · intro h
    exact miss (congrArg UInt8.toBitVec h)

structure CountExit (n : Nat) (x y : View) : Prop where
  result : (y.pc = 0x20a4c2 ∧ y.regs[0] = 0) ∨
    (y.pc = 0x20a4a0 ∧ y.regs[1] = bump n ∧ 0 < n)
  keep : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = x.ram

theorem countExit (ip : x.pc = 0x20a4bc) (count : x.regs[1] = bump (n+1))
    (bound : n < 200000) :
    NicExec.GuardCert (2 + (if n = 0 then 1 else 0)) x (CountExit n x) := by
  refine (retry ip count bound).bind ?_
  intro y hy
  have keep := hy.keep.mono (d := [0,1]) (by simp)
  by_cases z : n = 0
  · rw [ite_eq_left z]
    refine (timeout (hy.pc.trans (ite_eq_left z))).weaken ?_
    rintro t ⟨pc,zero,regs,mem⟩
    exact ⟨.inl ⟨pc,zero⟩,keep.trans (regs.mono (by simp)),mem.trans hy.ram⟩
  rw [ite_eq_right z]
  exact .done ⟨.inr ⟨hy.pc.trans (ite_eq_right z),hy.count,by omega⟩,keep,hy.ram⟩

end Kernel.Proofs.Direct.Console.Decide
