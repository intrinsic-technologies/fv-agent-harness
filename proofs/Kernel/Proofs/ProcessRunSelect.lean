import Kernel.Proofs.ProcessRunCopyCalls
import Kernel.Proofs.UserCopyRunSlotLeaf
import Kernel.Proofs.UserMapRunSlotRegs
import Kernel.Proofs.SlotEntry

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule ProcessRun.ip201458
slot_rule ProcessRun.ip20145f
slot_rule ProcessRun.ip201467
slot_rule ProcessRun.ip20146c
slot_rule ProcessRun.ip201472
slot_rule ProcessRun.ip201482

theorem ip201455 : Site 0x201455 (Direct.PrepCert.Form.move32X 0x44 0xf0) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20146f : Site 0x20146f (Direct.UserMap.sub64 0x48 0xc1) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip201476 : Site 0x201476 (Direct.UserMap.imul32Imm32 0xc1 0xb823ee09) :=
  ⟨UserMap.imul32Imm32_ok _ _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20147c : Site 0x20147c (Direct.UserMap.cmpMem32Reg 0 (.rip 0xbd76)) :=
  ⟨UserMap.cmpMem32Reg_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.UserMap.cmpMem32Reg_local _ _,by decide +kernel,by intro s t; rfl⟩

variable {rs : Regs} {m : Ram} {p c : Fin 16} {x y : View}

def ownsFp (m : Ram) (p : Fin 16) : Bool :=
  memLoad m 0x20d1f8 32 == (bump p.val).setWidth 32

theorem stride_eq (c : Fin 16) : bump c.val * 0x390#64 = forkOff c.val := by
  change BitVec.ofNat 64 c.val * BitVec.ofNat 64 912 = _
  rw [← BitVec.ofNat_mul,Nat.mul_comm]
  rfl

theorem child_ptr (c : Fin 16) : forkOff c.val + 0x20d210#64 = entryAddr c := by
  have h := ProcRecovery.fork_field c 0
  simpa using h

structure ForkCompared (rs : Regs) (m : Ram) (p c : Fin 16) (y : View) : Prop where
  pc : y.pc = 0x20147c
  sp : y.regs[4] = 0x123fef0
  regs : ForkLocals rs p c y.regs
  ax : y.regs[0] = bump p.val
  ram : y.ram = m

theorem fork_addresses (h : ForkAtTarget rs m p x)
    (pc : x.pc = 0x201455) (idx : x.regs[14] = bump c.val) :
    Cert 8 x (ForkCompared rs x.ram p c) := by
  have low := SlotInit.move_low (k := c.val) (by omega)
  apply Cert.atPc pc
  slot_step ip201455 with [Direct.PrepCert.Form.move32X,idx,low]
  slot_step ip201458 with [stride_eq]
  slot_step ip20145f with [child_ptr]
  slot_step ip201467 with []
  slot_step ip20146c with [h.parent]
  slot_step ip20146f with [Direct.UserMap.sub64,Direct.UserMap.sub_value]
  slot_step ip201472 with []
  slot_step ip201476 with [Direct.UserMap.imul32Imm32,Direct.UserMap.imul_value]
  apply Cert.done
  refine ⟨rfl,by simpa using h.sp,⟨?_,?_,?_,?_,?_⟩,?_,rfl⟩
  · simpa using h.parent
  · simp
  · simpa using h.r13
  · simpa using idx
  · simp
  · simpa using Direct.UserMap.proc_slot32 p

structure FpChoice (rs : Regs) (m : Ram) (p c : Fin 16) (y : View) : Prop where
  pc : y.pc = if ownsFp m p then 0x201484 else 0x20148c
  sp : y.regs[4] = 0x123fef0
  regs : ForkLocals rs p c y.regs
  ram : y.ram = m
  saved : ForkSaved rs y.ram

theorem fork_fp_choice (h : ForkAtTarget rs m p x)
    (pc : x.pc = 0x201455) (idx : x.regs[14] = bump c.val) :
    Cert 10 x (FpChoice rs x.ram p c) := by
  apply Cert.bind (m := 2) (fork_addresses h pc idx)
  intro z g
  apply Cert.atPc g.pc
  refine Cert.issue ip20147c rfl ?_ fun _ => ?_
  · exact fpuOwner.mono fun _ hp => Workspace.input hp
  · change Cert 1 ⟨0x201482,z.regs,(cmpSpec (memLoad z.ram 0x20d1f8 32)
        (z.regs[0].setWidth 32)).store z.flags,z.ram⟩ _
    refine Cert.jcc ip201482 0x20148c 0x201484 (by decide) rfl (by decide) rfl ?_
    apply Cert.done
    refine ⟨?_,g.sp,g.regs,g.ram,g.ram.symm ▸ h.saved⟩
    have flip (b : Bool) : (if !b then 0x20148c#64 else 0x201484) =
        (if b then 0x201484 else 0x20148c) := by cases b <;> rfl
    change (if condHolds 5 (StatusFlags.ofRFLAGS ((cmpSpec (memLoad z.ram 0x20d1f8 32)
      (z.regs[0].setWidth 32)).store z.flags)) then 0x20148c else 0x201484) = _
    rw [StatusFlags.ofRFLAGS_store,neq_branch,g.ram,g.ax]
    exact flip _

theorem FpChoice.save (g : FpChoice rs m p c y) (owner : ownsFp m p = true) :
    Cert 2 y (ForkCall rs p c y.ram 0x2074b0 0x20148c (entryAddr p)) :=
  fork_save_fp (by simpa [owner] using g.pc) g.sp g.regs

theorem FpChoice.copy (g : FpChoice rs m p c y) (other : ownsFp m p = false) :
    Cert 3 y (fun z => ForkCall rs p c y.ram 0x205760 0x201497 (entryAddr c) z ∧
        z.regs[6] = entryAddr p) :=
  fork_image_call (by simpa [other] using g.pc) g.sp g.regs

end Kernel.Proofs.Direct.SlotModel.ProcessRun
