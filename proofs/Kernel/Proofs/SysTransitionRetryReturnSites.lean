import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.ScheduleRunRetryStack

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_workspace)
open Kernel.Proofs.Direct.SlotModel.Schedule (scanTop retrySp current)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20858a : Site 0x20858a (Form.test8X 0x45 0xff) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytesX_raw _ _ (by unfold RexPrefix; decide) rfl),
    Form.test8X_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20858d : Site 0x20858d (Form.jcc 4 0x33) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20858f : Site 0x20858f (Form.load32 6 (.rip 0x4c5b)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,Form.load32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208595 : Site 0x208595 (Form.imul64Imm32 0x48 0xce 0x390) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl,
    Form.imul64Imm32_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20859c : Site 0x20859c (Form.imm32 0xba 0xffffffff) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2085a1 : Site 0x2085a1 (Form.cmp64 0x48 0xd6) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2085a4 : Site 0x2085a4 (Form.lea 0x48 2 (.base 1 (.d32 0x20d4e8))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2085ab : Site 0x2085ab (Form.imm32 0xb9 0x20d010) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2085b0 : Site 0x2085b0 (Form.cmov64 0x48 4 0xd1) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2085b4 : Site 0x2085b4 (Form.load64 0x48 7 (.base 2 .none)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2085b7 : Site 0x2085b7 (Form.move 0x49 0xc7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2085ba : Site 0x2085ba (Form.call 0xffffef2d) :=
  ⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip2085bf : Site 0x2085bf (Form.move 0x4c 0xf8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

def slotWord : Option (Fin 16) → BitVec 32
  | none => 0xffffffff
  | some j => BitVec.ofNat 32 j.val

def rootAddr : Option (Fin 16) → Addr
  | none => 0x20d010
  | some j => fieldAddr j 728

structure RestoreRoot (m : Ram) (u : Option (Fin 16)) : Prop where
  cur : current m = slotWord u
  word : memLoad m (rootAddr u) 64 = Kernel.Proofs.Direct.Schedule.root u
  tables : Kernel.Proofs.Direct.Schedule.Installed m u

theorem rootAddr.input (u : Option (Fin 16)) : Inside Inputs (rootAddr u) 8 := by
  cases u with
  | none => unfold rootAddr; direct_bounds
  | some j => exact (field_workspace j (off := 728) (n := 8) (by decide)).mono fun _ hp => .inl hp

variable {x : View} {idle : Bool} {j : Fin 16}

structure RestoreCall (sp : Addr) (r : Addr) (x y : View) : Prop where
  pc : y.pc = 0x2074ec
  top : y.regs[4] = sp
  src : y.regs[7] = r
  result : y.regs[15] = x.regs[0]
  keep : KeepsRegs [1,2,4,6,7,15] x.regs y.regs
  mem : y.ram = memStore x.ram sp 0x2085bf#64

theorem restore_skip (pc : x.pc = 0x20858a) (bit : x.regs[15].setWidth 8 = 0) :
    Registry.PC.Journal.Cert 2 x (fun y => y.pc = 0x2085c2 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip20858a rfl unchanged) with [Form.test8X,PrepCert.Form.testBytesX]
  refine AvoidCert.jcc (mark _ _ ip20858d rfl unchanged) 0x2085c2 0x20858f
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,bit,Form.test_zero]
  decide

theorem restore_fall (pc : x.pc = 0x20858a) (bit : x.regs[15].setWidth 8 = 1) :
    Registry.PC.Journal.Cert 2 x (fun y => y.pc = 0x20858f ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip20858a rfl unchanged) with [Form.test8X,PrepCert.Form.testBytesX]
  refine AvoidCert.jcc (mark _ _ ip20858d rfl unchanged) 0x2085c2 0x20858f
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,bit,Form.test_zero]
  decide

theorem cond_cmp (a b : Addr) : condHolds 4 (cmpSpec a b) = (a == b) := cmpSpec_ZF a b

theorem restore_load (pc : x.pc = 0x20858f) (sp : x.regs[4] = scanTop idle)
    (u : Option (Fin 16)) (cur : current x.ram = slotWord u) :
    Registry.PC.Journal.Cert 10 x
      (RestoreCall (retrySp idle) (memLoad x.ram (rootAddr u) 64) x) := by
  have load : memLoad x.ram 0x20d1f0 32 = slotWord u := cur
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip20858f rfl unchanged) with [load]
  · first
    | exact currentSlot.mono fun _ hp => hp.input
    | slot_guard []
  slot_avoid_step (mark _ _ ip208595 rfl unchanged) with
    [Form.imul64Imm32,Form.mulImm32,Form.mul_value]
  slot_avoid_step (mark _ _ ip20859c rfl unchanged) with []
  slot_avoid_step (mark _ _ ip2085a1 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip2085a4 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip2085ab rfl unchanged) with []
  slot_avoid_step (mark _ _ ip2085b0 rfl unchanged) with [StatusFlags.ofRFLAGS_store,cond_cmp]
  slot_avoid_step (mark _ _ ip2085b4 rfl unchanged) with []
  · have addr : ∀ a : Addr, a = rootAddr u → Inside Inputs a 8 :=
      fun a h => h ▸ rootAddr.input u
    apply addr
    clear addr
    have word : memLoad x.ram 2150896#64 32 = slotWord u := cur
    rw [word]
    clear word load cur
    cases u with
    | none => decide +kernel
    | some j => revert j; decide +kernel
  slot_avoid_step (mark _ _ ip2085b7 rfl unchanged) with []
  refine AvoidCert.call (mark _ _ ip2085ba rfl unchanged) 0x2074ec 0x2085bf
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · cases idle <;> slot_guard [sp,scanTop]
  · apply Registry.PC.Journal.above <;> simp [sp] <;> cases idle <;> decide
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp]; exact Schedule.retrySp.sub idle,?_,by simp,?_,
    by simp [sp]; cases idle <;> rfl⟩
  · simp
    have word : memLoad x.ram 2150896#64 32 = slotWord u := cur
    rw [word]
    congr 1
    clear word load cur
    cases u with
    | none => decide +kernel
    | some j => revert j; decide +kernel
  · intro r hr keep
    simp at keep
    simp (disch := omega)

theorem restore_tail (pc : x.pc = 0x2085bf) :
    Registry.PC.Journal.Cert 1 x (fun y => y.pc = 0x2085c2 ∧ y.regs[0] = x.regs[15] ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip2085bf rfl unchanged) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,rfl⟩
  intro r hr keep
  simp at keep
  simp (disch := omega)

end Kernel.Proofs.Direct.SlotModel.SysTransition
