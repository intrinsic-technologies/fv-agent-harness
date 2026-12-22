import Kernel.Proofs.WordCompareOpenMode
import Kernel.Proofs.WordCompareOpenExit

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Route
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoMode)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {x y : View} {i : Nat} {r : Option Nat}

structure Same (x : View) (dest : Addr) (y : View) : Prop where
  pc : y.pc = dest
  regs : y.regs = x.regs
  ram : y.ram = x.ram

theorem sign (h : Ofile.Post x i r y) (af : Bool) :
    (if condHolds 8 (testSpec af y.regs[0] y.regs[0]) then 0x203ece else 0x203e7a : Addr) =
      (if r = none then 0x203ece else 0x203e7a) := by
  rw [h.ax]
  cases r with
  | none => rfl
  | some j =>
    have hj := (h.effects.selected j rfl).1
    have small : (bump j).toNat = j := addr_nat (by omega)
    change (if (bump j &&& bump j).msb then _ else _) = (0x203e7a : Addr)
    rw [BitVec.and_self,BitVec.msb_eq_decide,small,decide_eq_false (by omega)]
    rfl

theorem result (h : Ofile.Post x i r y) :
    Cert 2 y (Same y (if r = none then 0x203ece else 0x203e7a)) := by
  apply Cert.atPc h.pc
  slot_step ip203e75 with []
  refine Cert.jcc ip203e78 0x203ece 0x203e7a (by decide) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  exact .done ⟨sign h _,rfl,rfl⟩

theorem flag (pc : x.pc = 0x203e7a) :
    Cert 2 x (Same x (if x.regs[3].setWidth 32 &&& 0x200 = 0 then 0x203eac else 0x203e82)) := by
  apply Cert.atPc pc
  slot_step ip203e7a with [Direct.UserMap.test32Imm32]
  refine Cert.jcc ip203e80 0x203eac 0x203e82 (by decide) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  refine .done ⟨?_,rfl,rfl⟩
  change (if (x.regs[3].setWidth 32 &&& 0x200 == 0) then 0x203eac else 0x203e82 : Addr) = _
  simp

theorem existing (pc : x.pc = 0x203e82) :
    Cert 2 x (Same x (if x.regs[13].setWidth 32 = 0 then 0x203e87 else 0x203eac)) := by
  apply Cert.atPc pc
  slot_step ip203e82 with [Direct.PrepMap.test32X]
  refine Cert.jcc ip203e85 0x203eac 0x203e87 (by decide) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  exact .done ⟨Direct.FsRun.Create.test32_branch _ _ _ _,rfl,rfl⟩

theorem rollback (pc : x.pc = 0x203ece) :
    Cert 2 x (Same x (if x.regs[13].setWidth 32 = 0 then 0x203efe else 0x203ed3)) := by
  apply Cert.atPc pc
  slot_step ip203ece with [Direct.PrepMap.test32X]
  refine Cert.jcc ip203ed1 0x203efe 0x203ed3 (by decide) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  exact .done ⟨Direct.FsRecovery.Inode.branch32 _ _ _ _,rfl,rfl⟩

theorem modeBranch (v : BitVec 32) (yes no : Addr) :
    (if condHolds 4 (cmpSpec (0xf000 &&& v) 0x4000) then yes else no) =
      if v &&& 0xf000 = 0x4000 then yes else no := by
  rw [BitVec.and_comm,Direct.PrepParams.cmp_je]
  simp

theorem directory (hi : i < 256) (pc : x.pc = 0x203e87)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i)) :
    Cert 5 x (fun y =>
      y.pc = (if Mode.bits x.ram i = 0x4000 then 0x203eac else 0x203e9e) ∧
      KeepsRegs [1,2] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip203e87 with [Direct.Form.lea,leaSpec,base,Mode.modeEa]
  slot_step ip203e8f with []
  slot_step ip203e94 with [Direct.EntryRestore.Nic.Wait.mask,Direct.UserMap.and_value]
  · exact ((FsRecovery.Inode.inode hi).sub 16 4 (by decide)).mono fun _ => Workspace.input
  slot_step ip203e96 with [Direct.PrepMap.cmpImm32,Mode.maskLow]
  refine Cert.jcc ip203e9c 0x203eac 0x203e9e (by decide) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,?_,rfl⟩
  · exact modeBranch (inoMode x.ram i) 0x203eac 0x203e9e
  · intro k hk free
    simp at free
    simp (disch := omega)

theorem exhausted (pc : x.pc = 0x203ece) (sp : x.regs[4] = 0x123fed0)
    (old : x.regs[13].setWidth 32 = 0) {rs : Regs} (saved : Saved rs x.ram) :
    Cert 10 x (Returned rs x) := by
  refine (rollback pc).bind (m := 8) ?_
  rintro y ⟨next,regs,ram⟩
  rw [ite_eq_left old] at next
  refine (restore next (by rw [regs,sp]) (r := rs) (by rw [ram]; exact saved)).weaken ?_
  intro z h
  exact ⟨h.pc,h.sp,by rw [h.ax,regs],h.bx,h.bp,h.r12,h.r13,h.r14,h.r15,
    by rw [← regs]; exact h.keep,h.ram.trans ram⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Route
