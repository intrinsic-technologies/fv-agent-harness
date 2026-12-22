import Kernel.Proofs.FamilyExecCommitVectorEnd
import Kernel.Proofs.RoleLoaderVector

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
open Direct.RoleLoader (ArgBuffer OnStack vec_length)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {x : View} {i : Fin 16} {m : Ram} {ptr len : Addr} {argc envc total : Nat}

def execVectorBytes (total : Nat) : Addr := bump (8*(total+5))

def execVectorAddr (ptr : Addr) (total : Nat) : Addr :=
  (ptr - execVectorBytes total) &&& 0xfffffffffffffff0

theorem execVectorSize (bound : total ≤ 32) :
    (execVectorBytes total).toNat = 8*(total+5) := addr_nat (by omega)

theorem execVectorBuffer (bound : total ≤ 32) : ArgBuffer 0x211c20 (execVectorBytes total) := by
  unfold ArgBuffer
  rw [execVectorSize bound]
  simp only [BitVec.reduceToNat]
  omega

theorem execVectorFits (small : len.toNat ≤ 4096) (bound : total ≤ 32) :
    OnStack (execVectorAddr (execStringAddr len) total) (execVectorBytes total) := by
  obtain ⟨lo,hi⟩ := execStringAddr.bounds small
  have size := execVectorSize bound
  have fit : execVectorBytes total ≤ execStringAddr len := by rw [BitVec.le_def]; omega
  unfold OnStack execVectorAddr
  rw [execAlignNat,BitVec.toNat_sub_of_le fit]
  omega

structure ExecVectorCall (i : Fin 16) (ptr : Addr) (m : Ram) (total : Nat) (x : View) : Prop where
  call : ExecStackCopy i (execVectorAddr ptr total) 0x211c20 (execVectorBytes total) 0x20195e x
  saved : memLoad x.ram 0x123fe60 64 = execVectorAddr ptr total
  frame : Frame ExecStackLocal m x.ram

theorem execVectorPush (h : ExecVectorEnd i ptr m total x) (bound : total ≤ 32) :
    PhysicalJournal.Cert 8 x (ExecVectorCall i ptr m total) := by
  have sp : x.regs[4] = 0x123fe50 := h.sp
  have bp : x.regs[5] = 0x123fe90 := h.bp
  have scale := execVectorScale (k := total+5) (by omega)
  apply AvoidCert.atPc h.pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20193f rfl unchanged rfl)
    with [Direct.Form.shl64,vec_length,h.words,scale]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201943 rfl unchanged rfl)
    with [Direct.Form.sub64,Direct.UserMap.sub64,Direct.UserMap.sub_value,h.ptrEq]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201946 rfl unchanged rfl)
    with [Direct.Form.imm83,Direct.Form.immGroup,Direct.Form.ImmMode.code,Direct.Form.ImmMode.width,
      Direct.Form.ImmMode.word,Direct.Form.ImmMode.rm,Direct.Form.ImmMode.reg,Direct.Form.ImmMode.byte,
      byteRegGpr,Direct.Form.sub_value,Direct.Form.mul_value,Direct.UserMap.and_value,
      Direct.Form.immXor_value]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20194a rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20194f rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201952 rfl unchanged rfl) with [bp]
  · slot_guard [bp]
  · exact PhysicalJournal.above (by decide) (by decide)
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201956 rfl unchanged rfl) with []
  refine AvoidCert.call (markOther _ _ SlotModel.RoleLoader.ip201959 rfl unchanged rfl)
    0x205b90 0x20195e (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · rw [sp]
    exact PhysicalJournal.above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨⟨rfl,by simp [sp],by simpa using h.bp,by simpa using h.bx,
    by simp [execVectorAddr,execVectorBytes],by simp,by simp [execVectorBytes],
    by simpa using h.bx,by simp [sp,word64_at]⟩,?_,?_⟩
  · simp only [sp]
    exact (read_past _ 0x123fe48 0x20195e#64 0x123fe60 64 (by decide)).trans
      (word64_at _ _ _)
  · simp only [sp]
    exact (h.frame.trans (execStackWrite _ (.inr rfl))).trans (execStackWrite _ (.inl rfl))

theorem execVectorCall (pc : x.pc = 0x201881) (regs : ExecVecRegs i ptr x)
    (a : memLoad x.ram 0x210b10 32 = BitVec.ofNat 32 argc)
    (e : memLoad x.ram 0x210b14 32 = BitVec.ofNat 32 envc) (bound : argc + envc ≤ 32) :
    PhysicalJournal.Cert (execVectorCost argc envc + 8) x
      (ExecVectorCall i ptr x.ram (argc+envc)) :=
  AvoidCert.bind (execVectorEnd pc regs a e bound) fun _ h => execVectorPush h bound

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
