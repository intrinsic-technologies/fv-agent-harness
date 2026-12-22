import Kernel.Proofs.ProcessRunSlot
import Kernel.Proofs.ProcRecoverySlots
import Kernel.Proofs.DwordCompareRegsSlot

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Proc Kernel.Proofs.Direct.ProcessRun
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

namespace ProcessRun
irq_rule X86Proofs.inc_r32_rex_step

def inc32X (rex m : UInt8) : Form :=
  Form.alu [rex,0xff,m] (rmReg rex m) 0 fun x _ =>
    incSpec (StatusFlags.ofRFLAGS x.flags) ((x.reg (rmReg rex m)).setWidth 32)

theorem inc32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Verified (inc32X rex m) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.inc_r32_rex_step s h rex m hr hm hu hc lo

end ProcessRun

namespace SlotModel.ProcessRun
slot_rule ProcessRun.inc32X_ok

theorem ip201430 : Site 0x201430 (cmpDword (.base 1 (.d32 0x210dc0)) 0) :=
  ⟨cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,cmpDword_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip201437 : Site 0x201437 (Form.jcc 4 0x12) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip201439 : Site 0x201439 (inc32X 0x41 0xc6) :=
  ⟨inc32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20143c : Site 0x20143c (Form.addImm32 0x48 0xc1 0x390) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip201443 : Site 0x201443 (Form.jcc 5 0xeb) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip201445 : Site 0x201445 (Form.imm32X 0x41 0xbe 0xffffffff) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20144f : Site 0x20144f (Form.jcc32 4 0x176) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

variable {k left : Nat} {x y : View}

def scanWord (m : Ram) (k : Nat) :=
  memLoad m (exitOff (3+k) + 0x210dc0) 32

def scanCost (m : Ram) : Nat → Nat → Nat
  | 0, _ => 0
  | left + 1, k =>
    if scanWord m k = 0 then 2
    else 2 + (3 + (if left = 0 then 1 else scanCost m left (k+1)))

theorem scan_test (pc : x.pc = 0x201430) (c : ProcRecovery.Candidate k x.regs[1] x.regs[14]) :
    Cert 2 x (fun y => y.pc = (if scanWord x.ram k = 0 then 0x20144b else 0x201439) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  refine Cert.issue ip201430 rfl ?_ fun _ => ?_
  · change Inside Inputs (x.regs[1] + 0x210dc0) 4
    obtain ⟨i,_,addr,_⟩ := c.child
    rw [addr]
    exact proc_input i (off := 688) (n := 4) (by decide)
  · change Cert 1 ⟨0x201437,x.regs,
      (cmpSpec (memLoad x.ram (x.regs[1]+0x210dc0) 32) 0).store x.flags,x.ram⟩ _
    refine Cert.jcc ip201437 0x20144b 0x201439 (by decide) rfl (by decide) rfl ?_
    apply Cert.done
    refine ⟨?_,rfl,rfl⟩
    simp only [StatusFlags.ofRFLAGS_store,cap_zero,c.disp,beq_iff_eq,scanWord]
    congr 1 <;> exact Subsingleton.elim _ _

structure Advanced (k : Nat) (x y : View) : Prop where
  pc : y.pc = if k = 12 then 0x201445 else 0x201430
  keep : KeepsRegs [1,14] x.regs y.regs
  ram : y.ram = x.ram
  next : k ≠ 12 → ProcRecovery.Candidate (k+1) y.regs[1] y.regs[14]

theorem scan_advance (pc : x.pc = 0x201439)
    (c : ProcRecovery.Candidate k x.regs[1] x.regs[14]) :
    Cert 3 x (Advanced k x) := by
  have bound := c.bound
  have stop : (addSpec x.regs[1] 912).2.ZF = decide (k = 12) := by
    rw [c.disp,ProcRecovery.scan_stop ⟨3+k,by omega⟩]
    simp only [show 3+k = 15 ↔ k = 12 by omega]
  apply Cert.atPc pc
  slot_step ip201439 with [inc32X]
  slot_step ip20143c with []
  refine Cert.jcc ip201443 0x201430 0x201445 (by decide +kernel) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,?_,rfl,?_⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    change (if !(addSpec x.regs[1] 912).2.ZF then 0x201430 else 0x201445) = _
    rw [stop]
    by_cases last : k = 12 <;> simp [last]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · intro more
    simpa using c.step (stop.trans (decide_eq_false more))

structure Scanned (x y : View) : Prop where
  pc : y.pc = 0x20144b
  keep : KeepsRegs [1,14] x.regs y.regs
  ram : y.ram = x.ram
  choice : y.regs[14] = 0xffffffff ∨
    ∃ i : Fin 16, 3 ≤ i.val ∧ y.regs[14] = bump i.val ∧ memLoad x.ram (fieldAddr i 688) 32 = 0

theorem scan_end (pc : x.pc = 0x201445) : Cert 1 x (Scanned x) := by
  apply Cert.atPc pc
  slot_step ip201445 with []
  apply Cert.done
  refine ⟨rfl,?_,rfl,.inl (by simp)⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.2]

theorem Scanned.before {z : View} (h : Scanned y z)
    (regs : KeepsRegs [1,14] x.regs y.regs) (mem : y.ram = x.ram) :
    Scanned x z := by
  refine ⟨h.pc,regs.trans h.keep,h.ram.trans mem,?_⟩
  rw [← mem]
  exact h.choice

theorem scan_loop (left : Nat) (count : left+k = 13) (pc : x.pc = 0x201430)
    (c : ProcRecovery.Candidate k x.regs[1] x.regs[14]) :
    Cert (scanCost x.ram left k) x (Scanned x) := by
  induction left generalizing k x with
  | zero => have := c.bound; omega
  | succ left ih =>
    rw [scanCost]
    by_cases free : scanWord x.ram k = 0
    · rw [ite_eq_left free]
      apply Cert.weaken (scan_test pc c)
      rintro y ⟨dst,regs,mem⟩
      rw [ite_eq_left free] at dst
      let i : Fin 16 := ⟨3+k,by omega⟩
      refine ⟨dst,regs.symm ▸ KeepsRegs.refl x.regs _,mem,.inr ⟨i,by dsimp [i]; omega,?_,?_⟩⟩
      · rw [regs]; exact c.index
      · unfold scanWord at free
        rw [ProcRecovery.scan_state i] at free
        exact free
    · rw [ite_eq_right free]
      apply Cert.bind (scan_test pc c)
      rintro y ⟨dst,regs,mem⟩
      rw [ite_eq_right free] at dst
      have cy : ProcRecovery.Candidate k y.regs[1] y.regs[14] := by rw [regs]; exact c
      apply Cert.bind (scan_advance dst cy)
      intro z step
      have kept : KeepsRegs [1,14] x.regs z.regs := by rw [← regs]; exact step.keep
      have ram := step.ram.trans mem
      have dest := step.pc
      by_cases last : left = 0
      · rw [ite_eq_left last]
        rw [ite_eq_left (by omega : k = 12)] at dest
        exact (scan_end dest).weaken fun _ h => h.before kept ram
      · rw [ite_eq_right last,← ram]
        have more : k ≠ 12 := by omega
        rw [ite_eq_right more] at dest
        exact (ih (k := k+1) (by omega) dest (step.next more)).weaken fun _ h => h.before kept ram

theorem forkScan (pc : x.pc = 0x201430)
    (disp : x.regs[1] = 0xffffffffffffd1b0) (idx : x.regs[14] = 3) :
    Cert (scanCost x.ram 13 0) x (Scanned x) :=
  scan_loop 13 rfl pc (by rw [disp,idx]; exact ProcRecovery.start)

structure SelectedChild (x y : View) : Prop where
  keep : KeepsRegs [1,14] x.regs y.regs
  ram : y.ram = x.ram
  choice : y.pc = 0x2015cb ∨
    (y.pc = 0x201455 ∧ ∃ i : Fin 16, 3 ≤ i.val ∧ y.regs[14] = bump i.val ∧
      memLoad x.ram (fieldAddr i 688) 32 = 0)

theorem Scanned.select (h : Scanned x y) : Cert 2 y (SelectedChild x) := by
  apply Cert.atPc h.pc
  slot_step DwordCompare.ip20144b with [Direct.PrepCert.Form.cmp32X]
  refine Cert.jcc32 ip20144f 0x2015cb 0x201455 (by decide) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨h.keep,h.ram,?_⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rcases h.choice with none | ⟨i,hi,reg,free⟩
  · left
    rw [none]
    decide
  · refine .inr ⟨?_,i,hi,reg,free⟩
    rw [reg]
    have test : ∀ j : Fin 16,
        (if condHolds 4 (cmpSpec ((bump j.val).setWidth 32) 0xffffffff#32)
          then 0x2015cb#64 else 0x201455) = 0x201455 := by decide +kernel
    exact test i

theorem forkSelect (pc : x.pc = 0x201430)
    (disp : x.regs[1] = 0xffffffffffffd1b0) (idx : x.regs[14] = 3) :
    Cert (scanCost x.ram 13 0 + 2) x (SelectedChild x) :=
  (forkScan pc disp idx).bind fun _ h => h.select

end SlotModel.ProcessRun
end Kernel.Proofs.Direct
