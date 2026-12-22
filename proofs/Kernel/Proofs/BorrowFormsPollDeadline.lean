import Kernel.Proofs.BorrowFormsPollBuffer
import Kernel.Proofs.NanoTimeSlotCall
import Kernel.Proofs.SysTransitionPost

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule (procAddr)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip2086e6 : Site 0x2086e6 (Form.jcc 4 0x27) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2086e8 : Site 0x2086e8 (Direct.PrepMap.test32X 0x45 0xe4) :=
  ⟨PrepMap.test32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2086eb : Site 0x2086eb (Form.jcc 8 0x14) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2086f2 : Site 0x2086f2 (Direct.PrepCert.Form.move32X 0x44 0xe1) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2086f5 : Site 0x2086f5 (Form.mulImm32 0x48 0xc9 1000000) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2086fc : Site 0x2086fc (Form.add64 0x48 0xc1) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2086ff : Site 0x2086ff (Form.jmp8 7) :=
  ⟨Form.jmp8_ok _,Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip208701 : Site 0x208701 (Form.signed32 0x48 0xc1 0xffffffff) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208708 : Site 0x208708 (Form.store64 0x49 1 (.base 14 (.d32 0x300))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

variable {i : Fin 16} {x y z : View} {t ret v : Addr} {m n : Ram}

abbrev deadlineAddr (i : Fin 16) := fieldAddr i 768
def deadline (i : Fin 16) (m : Ram) := memLoad m (deadlineAddr i) 64
def interval (v : Addr) : Addr := ((v.setWidth 32).setWidth 64) * 1000000
def sampleTime (m : Ram) (tick : Addr) :=
  Direct.NanoTime.nanos (tick - Direct.NanoTime.boot m) (Direct.NanoTime.mhz m)

theorem proc_inside (i : Fin 16) {off k : Nat} (fit : off+k ≤ 912) :
    Inside Workspace (fieldAddr i off) k := by
  unfold Inside
  rw [field_nat i (by omega)]
  exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

structure Decision (next : Addr) (x y : View) : Prop where
  pc : y.pc = next
  regs : y.regs = x.regs
  ram : y.ram = x.ram

theorem check_state (ip : x.pc = 0x2086de) (proc : x.regs[14] = procAddr i) :
    Cert 2 x (Decision (if memLoad x.ram (fieldAddr i 688) 32 = 2 then 0x20870f else 0x2086e8) x) := by
  apply Cert.atPc ip
  slot_step DwordCompare.ip2086de with [Direct.DwordCompare.imm8X,Direct.DwordCompare.loadFlags,proc]
  · exact (proc_inside i (off := 688) (k := 4) (by decide)).mono fun _ hp => hp.input
  refine Cert.jcc ip2086e6 0x20870f 0x2086e8 (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  change (if condHolds 4 (StatusFlags.ofRFLAGS
    ((cmpSpec (memLoad x.ram (fieldAddr i 688) 32) 2).store x.flags)) then
      (0x20870f : Addr) else 0x2086e8) = _
  simp only [StatusFlags.ofRFLAGS_store,condHolds_4,cmpSpec_ZF,beq_iff_eq]
  rfl

theorem sign_test (a : BitVec 32) (af : Bool) :
    condHolds 8 (testSpec af a a) = a.msb := by
  change (a &&& a).msb = _
  rw [BitVec.and_self]

theorem check_sign (ip : x.pc = 0x2086e8) :
    Cert 2 x (Decision (if (x.regs[12].setWidth 32).msb then 0x208701 else 0x2086ed) x) := by
  apply Cert.atPc ip
  slot_step ip2086e8 with [Direct.PrepMap.test32X]
  refine Cert.jcc ip2086eb 0x208701 0x2086ed (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,sign_test]
  rfl

structure Chosen (v : Addr) (x y : View) : Prop where
  pc : y.pc = 0x208708
  cx : y.regs[1] = v
  keep : KeepsRegs [1] x.regs y.regs
  ram : y.ram = x.ram

theorem infinite_timeout (ip : x.pc = 0x208701) :
    Cert 1 x (Chosen 0xffffffffffffffff x) := by
  apply Cert.atPc ip
  slot_step ip208701 with []
  refine .done ⟨rfl,?_,?_,rfl⟩
  · rw [Vector.getElem_set_self]
  · intro j hj k
    simp at k
    simp [Ne.symm k]

theorem finite_timeout (ip : x.pc = 0x2086f2) :
    Cert 4 x (Chosen (interval x.regs[12] + x.regs[0]) x) := by
  apply Cert.atPc ip
  slot_step ip2086f2 with [Direct.PrepCert.Form.move32X]
  slot_step ip2086f5 with []
  slot_step ip2086fc with []
  refine Cert.jump ip2086ff 0x208708 (by decide) (by decide) rfl (.done ⟨rfl,?_,?_,rfl⟩)
  · rw [Vector.getElem_set_self]; rfl
  · intro j hj k
    simp at k
    simp [Ne.symm k]

def clockFrame (i : Fin 16) (t p : Addr) :=
  ¬ Window (t-368).toNat 24 p ∧ ¬ Window (deadlineAddr i).toNat 8 p

def deadlineValue (i : Fin 16) (m : Ram) (time tick : Addr) : Addr :=
  if memLoad m (fieldAddr i 688) 32 = 2 then deadline i m
  else if (time.setWidth 32).msb then 0xffffffffffffffff
  else interval time + sampleTime m tick

def deadlineCost (i : Fin 16) (m : Ram) (time : Addr) : Nat :=
  if memLoad m (fieldAddr i 688) 32 = 2 then 2
  else if (time.setWidth 32).msb then 6 else 28

structure Timed (i : Fin 16) (t : Addr) (x y : View) : Prop where
  pc : y.pc = 0x20870f
  keep : KeepsRegs [0,1,2,6] x.regs y.regs
  frame : Frame (clockFrame i t) x.ram y.ram
  value : ∃ tick, deadline i y.ram = deadlineValue i x.ram x.regs[12] tick

theorem clock_store (i : Fin 16) (fr : Frame (fun p => ¬ Window (t-368).toNat 24 p) m n)
    (v : Addr) : Frame (clockFrame i t) m (memStore n (deadlineAddr i) v) := by
  have b := field_nat i (off := 768) (by decide)
  refine Frame.afterWrite _ _ _ (fr.mono fun _ hp => hp.1) (by unfold deadlineAddr; omega) ?_
  exact fun _ hp lo hi => hp.2 ⟨lo,hi⟩

theorem ReadRegs.keep (h : ReadRegs i t x y) (regs : KeepsRegs [0,1,2,6] y.regs z.regs) :
    ReadRegs i t x z :=
  ⟨(regs 4 (by decide) (by decide)).trans h.sp,(regs 3 (by decide) (by decide)).trans h.bx,
    (regs 5 (by decide) (by decide)).trans h.bp,(regs 12 (by decide) (by decide)).trans h.r12,
    (regs 13 (by decide) (by decide)).trans h.r13,(regs 14 (by decide) (by decide)).trans h.r14,
    (regs 15 (by decide) (by decide)).trans h.r15⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
