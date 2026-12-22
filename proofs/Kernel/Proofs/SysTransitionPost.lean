import Kernel.Proofs.SysTransitionCall
import Kernel.Proofs.SysTransitionPostSites
import Kernel.Proofs.ProcessRunGetpid
import Kernel.Proofs.DwordCompareSlot
import Kernel.Proofs.LoaderBoundarySlot
import Kernel.Proofs.KernelTables.DispatchContract

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule Kernel.Proofs.KernelObjects.Dispatch
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem ip200ce1 : Site 0x200ce1 (Form.legacyStoreImm32 (.base 0 .none) 2) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

def stateCell (i : Fin 16) := stateAddr i.val.toUInt32.toBitVec
def raxCell (i : Fin 16) := tfRaxAddr i.val.toUInt32.toBitVec

theorem state_cell (i : Fin 16) : Schedule.stride i + 0x20d4c0#64 = stateCell i := by
  rw [← slot_stride]
  rfl

theorem rax_cell (i : Fin 16) : Schedule.stride i + 0x20d480#64 = raxCell i := by
  rw [← slot_stride]
  rfl

theorem state_field (i : Fin 16) : stateCell i = Direct.ProcessRun.fieldAddr i 688 :=
  (by decide +kernel : ∀ j : Fin 16, stateCell j = Direct.ProcessRun.fieldAddr j 688) i

theorem rax_field (i : Fin 16) : raxCell i = procTF i + 112 :=
  (by decide +kernel : ∀ j : Fin 16, raxCell j = procTF j + 112) i

theorem state_inside (i : Fin 16) : Inside Workspace (stateCell i) 4 := by
  rw [state_field]
  unfold Inside
  rw [Direct.ProcessRun.field_nat i (by decide)]
  exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

theorem rax_inside (i : Fin 16) : Inside Workspace (raxCell i) 8 := by
  rw [rax_field]
  exact (Schedule.procTF_inside i).sub 112 8 (by decide)

structure Reply (i : Fin 16) (x : View) : Prop where
  pc : x.pc = 0x200cae
  sp : x.regs[4] = 0x123ff20
  bx : x.regs[3] = stackTF
  stride : x.regs[15] = Schedule.stride i

structure Testing (i : Fin 16) (x : View) (pc : Addr) (y : View) : Prop where
  ip : y.pc = pc
  sp : y.regs[4] = 0x123ff20
  bx : y.regs[3] = stackTF
  stride : y.regs[15] = Schedule.stride i
  value : y.regs[0] = x.regs[0]
  mem : y.ram = x.ram

structure Unwind (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x200ce7
  sp : y.regs[4] = 0x123ff20
  bx : y.regs[3] = stackTF
  mem : y.ram = m

variable {x y : View} {i : Fin 16}

theorem ne_choice {n : Nat} (a b : BitVec n) (yes no : Addr) :
    (if condHolds 5 (cmpSpec a b) then no else yes) = (if a = b then yes else no) := by
  rw [neq_branch]
  simp

theorem check_runnable (h : Reply i x) :
    Cert 2 x (Testing i x (if memLoad x.ram (stateCell i) 32 = 1 then 0x200cb8 else 0x200ce7)) := by
  apply Cert.atPc h.pc
  slot_step DwordCompare.ip200cae with [Direct.DwordCompare.imm8X,
    Direct.DwordCompare.loadFlags,h.stride,state_cell]
  · exact (state_inside i).mono fun _ a => a.input
  refine Cert.jcc ip200cb6 0x200ce7 0x200cb8 (by decide) rfl (by decide) rfl ?_
  refine .done ⟨?_,h.sp,h.bx,h.stride,rfl,rfl⟩
  change (if condHolds 5 (StatusFlags.ofRFLAGS
    ((cmpSpec (memLoad x.ram (stateCell i) 32) 1).store x.flags))
      then (0x200ce7 : Addr) else 0x200cb8) = _
  rw [StatusFlags.ofRFLAGS_store,ne_choice]
  rfl

theorem check_block (h : Testing i x 0x200cb8 y) :
    Cert 3 y (Testing i x (if x.regs[0] = kBlock then 0x200cc7 else 0x200cd1)) := by
  apply Cert.atPc h.ip
  slot_step ip200cb8 with []
  slot_step ip200cc2 with []
  refine Cert.jcc ip200cc5 0x200cd1 0x200cc7 (by decide) rfl (by decide) rfl ?_
  refine .done ⟨?_,?_,?_,?_,?_,h.mem⟩
  · change (if condHolds 5 (StatusFlags.ofRFLAGS
      ((cmpSpec y.regs[0] kBlock).store y.flags)) then (0x200cd1 : Addr) else 0x200cc7) = _
    rw [StatusFlags.ofRFLAGS_store,h.value,ne_choice]
    rfl
  · simp [h.sp]
  · simp [h.bx]
  · simp [h.stride]
  · simp [h.value]

theorem check_seek (h : Testing i x 0x200cc7 y) :
    Cert 2 y (Testing i x (if memLoad x.ram (raxCell i) 64 = 6 then 0x200cd1 else 0x200cda)) := by
  apply Cert.atPc h.ip
  slot_step ip200cc7 with [h.stride,rax_cell]
  · exact (rax_inside i).mono fun _ a => a.input
  refine Cert.jcc ip200ccf 0x200cda 0x200cd1 (by decide) rfl (by decide) rfl ?_
  refine .done ⟨?_,h.sp,h.bx,h.stride,h.value,h.mem⟩
  change (if condHolds 5 (StatusFlags.ofRFLAGS
    ((cmpSpec (memLoad y.ram (raxCell i) 64) 6).store y.flags))
      then (0x200cda : Addr) else 0x200cd1) = _
  rw [StatusFlags.ofRFLAGS_store,h.mem,ne_choice]
  rfl

theorem result_store (h : Testing i x 0x200cd1 y) :
    Cert 2 y (Unwind (memStore x.ram (raxCell i) x.regs[0])) := by
  apply Cert.atPc h.ip
  slot_step ip200cd1 with [h.stride,rax_cell,h.value]
  · exact rax_inside i
  refine Cert.jump ip200cd8 0x200ce7 (by decide) (by decide) rfl ?_
  exact .done ⟨rfl,h.sp,h.bx,by simp [h.mem]⟩

def afterReply (i : Fin 16) (x : View) := dispatchStore i.val.toUInt32.toBitVec x.regs[0] x.ram

end Kernel.Proofs.Direct.SlotModel.SysTransition
