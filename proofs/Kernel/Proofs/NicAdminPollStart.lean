import Kernel.Proofs.NanoTimeGuard

namespace Kernel.Proofs.Direct.NicAdmin.Probe
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip208cfe : Site 0x208cfe (Form.imm32X 0x41 0xbc 0x26259ff) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208d09 : Site 0x208d09 (Form.move 0x48 0xc3) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208d0c : Site 0x208d0c (Form.nop [] (.base 0 (.d8 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.nop_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209c90 : Site 0x209c90 (Form.imm32X 0x41 0xbe 0x26259ff) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209c9b : Site 0x209c9b (Form.move 0x49 0xc5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209c9e : Site 0x209c9e Form.nop2 :=
  ⟨Form.nop2_ok,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

variable {x : View} {s : Addr}

structure Started (s next : Addr) (counter stamp : Fin 32) (x y : View) : Prop where
  pc : y.pc = next
  left : y.regs[counter.val] = 0x26259ff
  regs : KeepsRegs [0,1,2,6,counter.val,stamp.val] x.regs y.regs
  frame : Frame (fun p => ¬ Window s.toNat 24 p) x.ram y.ram

theorem caps_clock (ip : x.pc = 0x208cfe) (sp : x.regs[4] = 0x123fe90)
    (nz : NanoTime.mhz x.ram ≠ 0) :
    GuardCert 22 x (Started 0x123fe78 0x208d10 12 3 x) := by
  apply GuardCert.atPc ip
  guard_step ip208cfe with [Form.imm32X]
  refine GuardCert.bind (n := 19) (m := 2)
    (NanoTime.guarded (s := 0x123fe78) NanoTime.site208d04 rfl ?_ (by decide) (by decide) nz) ?_
  · simpa using sp
  rintro y ⟨tick,tm⟩
  apply GuardCert.atPc tm.pc
  guard_step ip208d09 with [Form.move]
  guard_step ip208d0c with [Form.nop]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,tm.frame⟩
  · simpa [show (12 : Fin 32).val = 12 by rfl] using tm.regs 12 (by decide) (by decide)
  · intro j hj ne
    change j ∉ [0,1,2,6,12,3] at ne
    simp at ne
    have same := tm.regs j hj (by simp [ne.1,ne.2.1,ne.2.2.1,ne.2.2.2.1])
    simpa [Ne.symm ne.2.2.2.2.1,Ne.symm ne.2.2.2.2.2] using same

theorem status_clock (ip : x.pc = 0x209c90) (sp : x.regs[4] = s+24)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8)
    (nz : NanoTime.mhz x.ram ≠ 0) :
    GuardCert 22 x (Started s 0x209ca0 14 13 x) := by
  apply GuardCert.atPc ip
  guard_step ip209c90 with [Form.imm32X]
  refine GuardCert.bind (n := 19) (m := 2)
    (NanoTime.guarded (s := s) NanoTime.site209c96 rfl ?_ lo hi nz) ?_
  · simpa using sp
  rintro y ⟨tick,tm⟩
  apply GuardCert.atPc tm.pc
  guard_step ip209c9b with [Form.move]
  guard_step ip209c9e with [Form.nop2]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,tm.frame⟩
  · simpa [show (14 : Fin 32).val = 14 by rfl] using tm.regs 14 (by decide) (by decide)
  · intro j hj ne
    change j ∉ [0,1,2,6,14,13] at ne
    simp at ne
    have same := tm.regs j hj (by simp [ne.1,ne.2.1,ne.2.2.1,ne.2.2.2.1])
    simpa [Ne.symm ne.2.2.2.2.1,Ne.symm ne.2.2.2.2.2] using same

end Kernel.Proofs.Direct.NicAdmin.Probe
