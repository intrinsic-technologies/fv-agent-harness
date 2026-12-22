import Kernel.Proofs.FsRecoveryPutPipe

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (zext32_low)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

variable {x : View} {o : BitVec 32}

theorem writer_guard (af : Bool) (a b : BitVec 32) :
    (if condHolds 5 (orSpec af a b).2 then (0x2022ad : Addr) else 0x20224f) =
      if a = 0 ∧ b = 0 then 0x20224f else 0x2022ad := by
  change (if !(a ||| b == 0) then _ else _) = _
  by_cases h : a = 0#32 <;> simp [h]

theorem writerCount (hp : o.toNat < 16) (pc : x.pc = 0x202239)
    (base : x.regs[0] = o.setWidth 64 * 4120#64) :
    Cert 5 x (fun y => y.pc = (if emptyAfter x.ram o.toNat 8 then 0x20224f else 0x2022ad) ∧
      KeepsRegs [1] x.regs y.regs ∧ y.ram = reduce x.ram o.toNat 8) := by
  have other : memLoad (reduce x.ram o.toNat 8) (pipeField o.toNat 4) 32 =
      count x.ram o.toNat 4 := other_count x.ram hp 8 (.inr rfl)
  apply Cert.atPc pc
  slot_step ip202239 with [base,writers_ea]
  · exact (pipe hp (by decide : 8+4 ≤ 20)).mono fun _ => Workspace.input
  slot_step ip20223f with [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,zext32_low]
  slot_step ip202241 with [base,writers_ea,zext32_low]
  · exact pipe hp (by decide)
  slot_step ip202247 with [orLoad32,base,readers_ea,zext32_low]
  · exact (pipe hp (by decide : 4+4 ≤ 20)).mono fun _ => Workspace.input
  refine Cert.jcc ip20224d 0x2022ad 0x20224f (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,?_,rfl⟩
  · refine Eq.trans (writer_guard _ (count x.ram o.toNat 8 - 1)
      (memLoad (reduce x.ram o.toNat 8) (pipeField o.toNat 4) 32)) ?_
    rw [other]
    rfl
  · intro k hk free
    have ne : 1 ≠ k := fun e => free (by simp [e])
    simp [ne]

theorem reader_guard (f : StatusFlags) (a : BitVec 32) :
    (if condHolds 5 (decSpec f a).2 then (0x2022ad : Addr) else 0x20228c) =
      if a - 1 = 0 then 0x20228c else 0x2022ad := by
  change (if !(a - 1 == 0) then _ else _) = _
  simp

theorem readerCount (hp : o.toNat < 16) (pc : x.pc = 0x202284)
    (base : x.regs[0] = o.setWidth 64 * 4120#64) :
    Cert 2 x (fun y => y.pc = (if count x.ram o.toNat 4 - 1 = 0 then 0x20228c else 0x2022ad) ∧
      y.regs = x.regs ∧ y.ram = reduce x.ram o.toNat 4) := by
  apply Cert.atPc pc
  slot_step ip202284 with [decMem32,base,readers_ea,Direct.RandomRun.dec_value]
  · exact pipe hp (by decide)
  refine Cert.jcc ip20228a 0x2022ad 0x20228c (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  exact ⟨reader_guard _ _,rfl,rfl⟩

theorem remaining (hp : o.toNat < 16) (pc : x.pc = 0x20228c)
    (base : x.regs[0] = o.setWidth 64 * 4120#64) :
    Cert 2 x (fun y => y.pc = (if count x.ram o.toNat 8 = 0 then 0x202295 else 0x2022ad) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip20228c with [Direct.ProcessRun.cmpDword,base,writers_ea]
  · exact (pipe hp (by decide : 8+4 ≤ 20)).mono fun _ => Workspace.input
  refine Cert.jcc ip202293 0x2022ad 0x202295 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  exact ⟨Direct.FsRecovery.Inode.cmp_nonzero _ _ _,rfl,rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
