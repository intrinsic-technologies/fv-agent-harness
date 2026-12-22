import Kernel.Proofs.FamilyVmMmapHugeFramePointer
import Kernel.Proofs.UserAllocRunCursor

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserAlloc (cursor2M inc2M)
set_option autoImplicit false
set_option maxRecDepth 8192

structure SearchHead (u : View) (hb : Addr) (q c : Nat) (y : View) : Prop where
  pc : y.pc = 0x20b9e0
  sp : y.regs[4] = 0x123fec0
  bp : y.regs[5] = 0x123ff10
  bx : y.regs[3] = cursor2M (q+1)
  run : y.regs[14] = bump (c * 0x200000)
  size : y.regs[13] = Direct.UserAlloc.hugeUp u.regs[2]
  edge : y.regs[15] = hb + 0x200000000#64

structure SearchCallAt (u : View) (hb : Addr) (q c : Nat) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x207880
  sp : z.regs[4] = 0x123feb8
  bp : z.regs[5] = 0x123ff10
  di : z.regs[7] = memLoad m 0x123fee0 64
  va : z.regs[6] = cursor2M q
  bx : z.regs[3] = cursor2M (q+1)
  run : z.regs[14] = bump (c * 0x200000)
  size : z.regs[13] = Direct.UserAlloc.hugeUp u.regs[2]
  edge : z.regs[15] = hb + 0x200000000#64
  ram : z.ram = memStore m 0x123feb8 (0x20b9f0 : Addr)

structure Tally (u : View) (hb : Addr) (q c : Nat) (z : View) : Prop where
  pc : z.pc = 0x20ba06
  sp : z.regs[4] = 0x123fec0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = cursor2M (q+1)
  run : z.regs[14] = bump (c * 0x200000)
  size : z.regs[13] = Direct.UserAlloc.hugeUp u.regs[2]
  edge : z.regs[15] = hb + 0x200000000#64

structure SearchFound (u : View) (q : Nat) (z : View) : Prop where
  pc : z.pc = 0x20ba1c
  sp : z.regs[4] = 0x123fec0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = cursor2M (q+1)
  size : z.regs[13] = Direct.UserAlloc.hugeUp u.regs[2]

theorem prevStep (q : Nat) : cursor2M (q+1) + 0xffffffffffe00000#64 = cursor2M q := by
  rw [← inc2M, BitVec.add_assoc, show 0x200000#64 + 0xffffffffffe00000#64 = 0#64 by decide,
    BitVec.add_zero]

theorem prevStepX (q : Nat) :
    cursor2M (q+1) + (0xffe00000#32).signExtend 64 = cursor2M q := by
  rw [show (0xffe00000#32).signExtend 64 = 0xffffffffffe00000#64 by decide]
  exact prevStep q

theorem runStep (c : Nat) : bump (c * 0x200000) + 0x200000#64 = bump ((c+1) * 0x200000) := by
  rw [Nat.succ_mul, ← bump_add]
  rfl

theorem runStepX (c : Nat) :
    bump (c * 0x200000) + (0x200000#32).signExtend 64 = bump ((c+1) * 0x200000) := by
  rw [show (0x200000#32).signExtend 64 = 0x200000#64 by decide]
  exact runStep c

theorem cursorOne : (0x200000000#64 : Addr) + 0x200000#64 = cursor2M (0+1) := by decide

theorem runZero : (0 : Addr) = bump (0 * 0x200000) := by decide

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.UserAlloc (cursor2M inc2M)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Vm (fixedOf HugeBackWithFramePointer test32Zero SearchHead SearchCallAt Tally SearchFound
  prevStep prevStepX runStep runStepX cursorOne runZero)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u y : View} {hb : Addr} {q c : Nat}

theorem Checked.Vm.searchEntry (h : HugeBackWithFramePointer u hb y) (nf : fixedOf u.regs[8] = 0)
    (fit : ¬ hb.toNat < u.regs[2].toNat) (room : ¬ (hb + 0x200000000#64).toNat ≤ (0x200000000#64 : Addr).toNat) :
    Journal.Cert 14 y (fun z => SearchHead u hb 0 0 z ∧ z.ram = y.ram) := by
  have cmp (a b : Addr) : condHolds 2#4 (cmpSpec a b) = decide (a.toNat < b.toNat) := rfl
  have jbe (a b : Addr) : condHolds 6#4 (cmpSpec a b) = decide (a.toNat ≤ b.toNat) := PrepParams.cmp_jbe a b
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b903 rfl Mx.unchanged) with [h.ax,h.bx,Form.lea]
  all_goals try first | exact True.intro | (simp [noGuard,Form.lea]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b907 rfl Mx.unchanged)
    with [Direct.Form.test32X,Direct.PrepMap.test32X]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b90a rfl Mx.unchanged)
    0x20b9a4 0x20b910 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  have hf := h.fixed
  refine AvoidCert.atPc (pc := 0x20b9a4)
    (by simp only [StatusFlags.ofRFLAGS_store,test32Zero,hf]; simpa using nf) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9a4 rfl Mx.unchanged) with [h.ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9a7 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9ae rfl Mx.unchanged) with [h.ax,h.len,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b9b1 rfl Mx.unchanged)
    0x20ba75 0x20b9b7 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b9b7) (by rw [cmp,decide_eq_false fit]; rfl) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9b7 rfl Mx.unchanged) with [h.bx,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b9ba rfl Mx.unchanged)
    0x20ba75 0x20b9c0 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b9c0) (by rw [jbe,decide_eq_false room]; rfl) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9c0 rfl Mx.unchanged)
    with [h.len,Form.addImm32,Form.add_value]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9c7 rfl Mx.unchanged)
    with [Direct.UserAlloc.and64Imm32,Direct.UserAlloc.and_value]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.UserAlloc.and64Imm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9ce rfl Mx.unchanged)
    with [h.bx,Form.addImm32,Form.add_value]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9d5 rfl Mx.unchanged)
    with [Form.xor32X,Direct.PrepCert.Form.xor32X,BitVec.xor_self]
  all_goals try first | exact True.intro | (simp [noGuard,Form.xor32X]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9d8 rfl Mx.unchanged) with [Direct.Form.nop]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.Form.nop]; done) | (direct_wide; done)
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · simp [Direct.Form.nop,h.sp]
  · simp [Direct.Form.nop,h.bpr]
  · rw [← cursorOne]; simp [Direct.Form.nop,h.bx]
  · rw [← runZero]; simp [Direct.Form.nop,Form.xor32X]
  · simp [Direct.Form.nop,h.len,Direct.UserAlloc.hugeUp]
  · simp [Direct.Form.nop,h.ax,h.bx]

theorem Checked.Vm.searchCall (h : SearchHead u hb q c y) :
    Journal.Cert 3 y (SearchCallAt u hb q c y.ram) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9e0 rfl Mx.unchanged)
    with [h.bx,Form.lea,prevStep,prevStepX]
  all_goals try first | exact True.intro | (simp [noGuard,Form.lea]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9e7 rfl Mx.unchanged) with [h.bp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  apply AvoidCert.call (Mx.mark _ _ SlotModel.UserAlloc.ip20b9eb rfl Mx.unchanged)
    0x207880 0x20b9f0 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  · simp only [h.sp]; exact stack8 (by decide) (by decide)
  · simp only [h.sp]; exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (simp [h.sp,h.bp,h.bx,h.run,h.size,h.edge,prevStep,prevStepX]; done) | simp [h.sp]

theorem Checked.Vm.tallyFree (pc : y.pc = 0x20b9f0) (ax : y.regs[0] = 0) (sp : y.regs[4] = 0x123fec0)
    (bp : y.regs[5] = 0x123ff10) (bx : y.regs[3] = cursor2M (q+1))
    (run : y.regs[14] = bump (c * 0x200000)) (size : y.regs[13] = Direct.UserAlloc.hugeUp u.regs[2])
    (edge : y.regs[15] = hb + 0x200000000#64) :
    Journal.Cert 5 y (fun z => Tally u hb q (c+1) z ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9f0 rfl Mx.unchanged) with [run]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9f3 rfl Mx.unchanged)
    with [Form.addImm32,Form.add_value,runStep,runStepX]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9fa rfl Mx.unchanged)
    with [Direct.Form.test32,Direct.PrepMap.test32,test32Zero,ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9fc rfl Mx.unchanged)
    with [Direct.Form.imm32X,Direct.Form.assign]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba02 rfl Mx.unchanged)
    with [Direct.Form.cmov64,Direct.Form.imm32X,Direct.Form.assign,Direct.Form.test32,Direct.PrepMap.test32,test32Zero,ax,run,runStep,runStepX]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.Form.cmov64]; done) | (direct_wide; done)
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  all_goals simp [Direct.Form.cmov64,Direct.Form.imm32X,Direct.Form.assign,Direct.Form.test32,Direct.PrepMap.test32,test32Zero,ax,sp,bp,bx,run,size,edge,runStep,runStepX]

theorem Checked.Vm.tallyUsed (pc : y.pc = 0x20b9f0) (ax : y.regs[0] = 1) (sp : y.regs[4] = 0x123fec0)
    (bp : y.regs[5] = 0x123ff10) (bx : y.regs[3] = cursor2M (q+1))
    (size : y.regs[13] = Direct.UserAlloc.hugeUp u.regs[2])
    (edge : y.regs[15] = hb + 0x200000000#64) :
    Journal.Cert 5 y (fun z => Tally u hb q 0 z ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9f0 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9f3 rfl Mx.unchanged)
    with [Form.addImm32,Form.add_value]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9fa rfl Mx.unchanged)
    with [Direct.Form.test32,Direct.PrepMap.test32,test32Zero,ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9fc rfl Mx.unchanged)
    with [Direct.Form.imm32X,Direct.Form.assign]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba02 rfl Mx.unchanged)
    with [Direct.Form.cmov64,Direct.Form.imm32X,Direct.Form.assign,Direct.Form.test32,Direct.PrepMap.test32,test32Zero,ax]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.Form.cmov64]; done) | (direct_wide; done)
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · simp [Direct.Form.cmov64,Direct.Form.imm32X,Direct.Form.assign,Direct.Form.test32,Direct.PrepMap.test32,test32Zero,sp]
  · simp [Direct.Form.cmov64,Direct.Form.imm32X,Direct.Form.assign,Direct.Form.test32,Direct.PrepMap.test32,test32Zero,bp]
  · simp [Direct.Form.cmov64,Direct.Form.imm32X,Direct.Form.assign,Direct.Form.test32,Direct.PrepMap.test32,test32Zero,bx]
  · rw [← runZero]; simp [Direct.Form.cmov64,Direct.Form.imm32X,Direct.Form.assign,Direct.Form.test32,Direct.PrepMap.test32,test32Zero,ax]
  · simp [Direct.Form.cmov64,Direct.Form.imm32X,Direct.Form.assign,Direct.Form.test32,Direct.PrepMap.test32,test32Zero,size]
  · simp [Direct.Form.cmov64,Direct.Form.imm32X,Direct.Form.assign,Direct.Form.test32,Direct.PrepMap.test32,test32Zero,edge]

theorem Checked.Vm.searchFound (h : Tally u hb q c y)
    (eq : bump (c * 0x200000) = Direct.UserAlloc.hugeUp u.regs[2]) :
    Journal.Cert 2 y (fun z => SearchFound u q z ∧ z.ram = y.ram) := by
  have je (a b : Addr) : condHolds 4#4 (cmpSpec a b) = (a == b) := PrepParams.cmp_je _ _
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba06 rfl Mx.unchanged) with [h.run,h.size,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20ba09 rfl Mx.unchanged)
    0x20ba1c 0x20ba0b (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20ba1c)
    (by rw [je,eq]; simp) ?_
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_⟩,rfl⟩
  · simp [h.sp]
  · simp [h.bp]
  · simp [h.bx]
  · simp [h.size]

theorem Checked.Vm.searchNext (h : Tally u hb q c y)
    (ne : bump (c * 0x200000) ≠ Direct.UserAlloc.hugeUp u.regs[2])
    (lt : (cursor2M (q+1)).toNat < (hb + 0x200000000#64).toNat) :
    Journal.Cert 6 y (fun z => SearchHead u hb (q+1) c z ∧ z.ram = y.ram) := by
  have cmp (a b : Addr) : condHolds 2#4 (cmpSpec a b) = decide (a.toNat < b.toNat) := rfl
  have je (a b : Addr) : condHolds 4#4 (cmpSpec a b) = (a == b) := PrepParams.cmp_je _ _
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba06 rfl Mx.unchanged) with [h.run,h.size,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20ba09 rfl Mx.unchanged)
    0x20ba1c 0x20ba0b (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20ba0b)
    (by rw [je]; simp [ne]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba0b rfl Mx.unchanged) with [h.bx,Form.lea,inc2M]
  all_goals try first | exact True.intro | (simp [noGuard,Form.lea]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba12 rfl Mx.unchanged) with [h.bx,h.edge,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba15 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20ba18 rfl Mx.unchanged)
    0x20b9e0 0x20ba1a (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b9e0) (by rw [cmp,decide_eq_true lt]; rfl) ?_
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · simp [h.sp]
  · simp [h.bp]
  · simp [Form.lea,h.bx,inc2M]
  · simp [h.run]
  · simp [h.size]
  · simp [h.edge]

theorem Checked.Vm.searchMiss (h : Tally u hb q c y)
    (ne : bump (c * 0x200000) ≠ Direct.UserAlloc.hugeUp u.regs[2])
    (ge : ¬ (cursor2M (q+1)).toNat < (hb + 0x200000000#64).toNat) :
    Journal.Cert 8 y (fun z => z.pc = 0x20ba75 ∧ z.regs[4] = 0x123fec0 ∧ z.regs[0] = 0xfffffffffffffff4 ∧
      z.ram = y.ram) := by
  have cmp (a b : Addr) : condHolds 2#4 (cmpSpec a b) = decide (a.toNat < b.toNat) := rfl
  have je (a b : Addr) : condHolds 4#4 (cmpSpec a b) = (a == b) := PrepParams.cmp_je _ _
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba06 rfl Mx.unchanged) with [h.run,h.size,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20ba09 rfl Mx.unchanged)
    0x20ba1c 0x20ba0b (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20ba0b)
    (by rw [je]; simp [ne]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba0b rfl Mx.unchanged) with [h.bx,Form.lea]
  all_goals try first | exact True.intro | (simp [noGuard,Form.lea]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba12 rfl Mx.unchanged) with [h.bx,h.edge,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba15 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20ba18 rfl Mx.unchanged)
    0x20b9e0 0x20ba1a (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20ba1a) (by rw [cmp,decide_eq_false ge]; rfl) ?_
  apply AvoidCert.jump (Mx.mark _ _ SlotModel.UserAlloc.ip20ba1a rfl Mx.unchanged)
    0x20ba6e (by decide +kernel) (by decide)
  · first | rfl | simp
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba6e rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp [h.sp]
  · simp

end Kernel.Proofs.Registry.PC.Journal
