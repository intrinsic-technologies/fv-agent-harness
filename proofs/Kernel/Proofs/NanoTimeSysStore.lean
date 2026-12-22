import Kernel.Proofs.NanoTimeSysMemory
import Kernel.Proofs.UserMapRunRegs

namespace Kernel.Proofs.Direct.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem ip206e1b : Site 0x206e1b (UserMap.sub64 0x48 0xc1) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

structure SavedRegs (s : Addr) (x z : View) : Prop where
  sp : z.regs[4] = s+8
  bp : z.regs[5] = s+56
  bx : z.regs[3] = x.regs[2]
  r14 : z.regs[14] = x.regs[7]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]

structure Stored (s : Addr) (x : View) (tick : Addr) (z : View) : Prop extends SavedRegs s x z where
  pc : z.pc = if x.regs[6] = 0 then 0x206e27 else 0x206e32
  dx : z.regs[2] = sec x tick
  ram : z.ram = baseRam s x tick

structure Adjusted (s : Addr) (x : View) (tick : Addr) (z : View) : Prop extends SavedRegs s x z where
  pc : z.pc = 0x206e32
  ram : z.ram = finalRam s x tick

variable {s tick : Addr} {x y : View}

theorem nonzero_branch (af : Bool) (id : Addr) :
    (if condHolds 5 (testSpec af id id) then (0x206e32 : Addr) else 0x206e27) =
    if id = 0 then 0x206e27 else 0x206e32 := by
  change (if !(id &&& id == 0) then _ else _) = _
  rw [BitVec.and_self]
  by_cases h : id = 0 <;> simp [h]

theorem store (stack : Stack s) (h : Parts s x tick y) :
    Cert 6 y (Stored s x tick) := by
  apply Cert.atPc h.pc
  reg_step ip206e10 with [Form.store64,h.bp,h.dx,BitVec.add_assoc]
  · exact stack.area.sub 16 8 (by decide)
  reg_step ip206e14 with [Form.mulImm32,Form.mul_value,h.dx]
  reg_step ip206e1b with [UserMap.sub64,UserMap.sub_value,h.cx]
  reg_step ip206e1e with [Form.store64,h.bp,BitVec.add_assoc]
  · exact stack.area.sub 24 8 (by decide)
  reg_step ip206e22 with [h.r15]
  direct_jcc ip206e25 to 0x206e32 else 0x206e27
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.r14
  · simpa using h.regs 12 (by decide) (by decide)
  · simpa using h.regs 13 (by decide) (by decide)
  · simp
    exact nonzero_branch _ _
  · simpa [sec] using h.dx
  · simp only [h.ram,baseRam,sec,nsec]
    exact congrArg (memStore _ (s+24)) (subSeconds (ns x tick))

def extra (x : View) : Nat := if x.regs[6] = 0 then 2 else 0

theorem epoch_input : Inside Inputs 0x629970 8 := by direct_bounds

theorem readEpoch (pc : y.pc = 0x206e27) :
    Cert 1 y (fun z => z.pc = 0x206e2e ∧ KeepsRegs [2] y.regs z.regs ∧
      z.regs[2] = y.regs[2] + epoch y.ram ∧ z.ram = y.ram) := by
  have dest : y.pc + 7 + (0x422b42#32).signExtend 64 = 0x629970 := by
    rw [pc]; decide +kernel
  refine Cert.issue ip206e27 pc ?_ (fun _ => ?_)
  · change Inside Inputs (y.pc + 7 + (0x422b42#32).signExtend 64) 8
    rw [dest]
    exact epoch_input
  apply Cert.done
  refine ⟨?_,?_,?_,rfl⟩
  · change y.pc + 7 = _
    rw [pc]; decide +kernel
  · intro j hj keep
    change (y.put 2 _)[j] = y.regs[j]
    simp at keep
    simp [View.put,Ne.symm keep]
  · change (y.put 2 (y.regs[2] + memLoad y.ram
      (y.pc + 7 + (0x422b42#32).signExtend 64) 64))[2] = _
    rw [dest]
    simp [View.put,epoch]

theorem storeEpoch (stack : Stack s) (pc : y.pc = 0x206e2e) (bp : y.regs[5] = s+56) :
    Cert 1 y (fun z => z.pc = 0x206e32 ∧ z.regs = y.regs ∧
      z.ram = memStore y.ram (s+16) y.regs[2]) := by
  apply Cert.atPc pc
  reg_step ip206e2e with [Form.store64,bp,BitVec.add_assoc]
  · exact stack.area.sub 16 8 (by decide)
  exact .done ⟨rfl,rfl,rfl⟩

theorem realtime (stack : Stack s) (pc : y.pc = 0x206e27) (bp : y.regs[5] = s+56) :
    Cert 2 y (fun z => z.pc = 0x206e32 ∧ KeepsRegs [2] y.regs z.regs ∧
      z.ram = memStore y.ram (s+16) (y.regs[2] + epoch y.ram)) := by
  apply (readEpoch pc).bind (m := 1)
  rintro z ⟨next,regs,dx,mem⟩
  apply (storeEpoch stack next ((regs 5 (by decide) (by decide)).trans bp)).weaken
  rintro t ⟨out,held,ram⟩
  refine ⟨out,by rw [held]; exact regs,?_⟩
  rw [ram,mem,dx]

theorem adjust (stack : Stack s) (h : Stored s x tick y) :
    Cert (extra x) y (Adjusted s x tick) := by
  by_cases hz : x.regs[6] = 0
  · have pc : y.pc = 0x206e27 := by rw [h.pc,ite_eq_left hz]
    rw [extra,ite_eq_left hz]
    apply (realtime stack pc h.bp).weaken
    rintro z ⟨next,regs,mem⟩
    refine ⟨⟨(regs 4 (by decide) (by decide)).trans h.sp,
      (regs 5 (by decide) (by decide)).trans h.bp,
      (regs 3 (by decide) (by decide)).trans h.bx,
      (regs 14 (by decide) (by decide)).trans h.r14,
      (regs 12 (by decide) (by decide)).trans h.r12,
      (regs 13 (by decide) (by decide)).trans h.r13⟩,next,?_⟩
    rw [mem,finalRam,ite_eq_left hz,h.dx,h.ram,epoch_read stack]
  · rw [extra,ite_eq_right hz]
    apply Cert.done
    refine ⟨h.toSavedRegs,?_,?_⟩
    · rw [h.pc,ite_eq_right hz]
    · rw [finalRam,ite_eq_right hz]
      exact h.ram

end Kernel.Proofs.Direct.NanoTime.Sys
