import Kernel.Proofs.FamilyVmMmapSearchJournal
import Kernel.Proofs.FamilyVmMmapHugeLoopJournal
import Kernel.Proofs.UserCopyRunAccess

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserAlloc (cursor2M inc2M)
set_option autoImplicit false
set_option maxRecDepth 8192

structure FreeHead (a E p : Nat) (y : View) : Prop where
  pc : y.pc = 0x20ba2a
  sp : y.regs[4] = 0x123fec0
  bp : y.regs[5] = 0x123ff10
  page : y.regs[12] = cursor2M p
  start : y.regs[13] = cursor2M a
  stop : y.regs[3] = cursor2M E

structure FreeCallAt (a E p : Nat) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x207930
  sp : z.regs[4] = 0x123feb8
  bp : z.regs[5] = 0x123ff10
  di : z.regs[7] = memLoad m 0x123fee0 64
  va : z.regs[6] = cursor2M p
  page : z.regs[12] = cursor2M p
  start : z.regs[13] = cursor2M a
  stop : z.regs[3] = cursor2M E
  ram : z.ram = memStore m 0x123feb8 (0x20ba36 : Addr)

theorem startA {q c : Nat} (le : c ≤ q+1) :
    cursor2M (q+1) + -bump (c * 0x200000) = cursor2M (q+1-c) := by
  have split : cursor2M (q+1) = cursor2M (q+1-c) + bump (c * 0x200000) := by
    unfold cursor2M
    rw [bump_add]
    congr 1
    omega
  rw [split]
  bv_omega

theorem startB {q c : Nat} (le : c ≤ q+1) :
    -bump (c * 0x200000) + cursor2M (q+1) = cursor2M (q+1-c) := by
  rw [BitVec.add_comm]
  exact startA le

theorem negFst (x : Addr) : (negSpec x).fst = -x := rfl

theorem noCarryA {q c : Nat} (pos : 0 < c) (le : c ≤ q+1) (hq : q < 16384) :
    condHolds 3#4 (addSpec (-bump (c * 0x200000)) (cursor2M (q+1))).2 = false := by
  rw [Direct.UserCopy.Access.carry,decide_eq_false_iff_not]
  simp only [BitVec.toNat_neg,cursor2M,bump,BitVec.toNat_ofNat]
  omega

theorem noCarryB {q c : Nat} (pos : 0 < c) (le : c ≤ q+1) (hq : q < 16384) :
    condHolds 3#4 (addSpec (cursor2M (q+1)) (-bump (c * 0x200000))).2 = false := by
  rw [Direct.UserCopy.Access.carry,decide_eq_false_iff_not]
  simp only [BitVec.toNat_neg,cursor2M,bump,BitVec.toNat_ofNat]
  omega

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.UserAlloc (cursor2M inc2M)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Vm (SearchFound FreeHead FreeCallAt startA startB negFst noCarryA noCarryB jneZero)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u y : View} {q c a E p : Nat}

theorem Checked.Vm.foundEntry (h : SearchFound u q y)
    (eq : bump (c * 0x200000) = Direct.UserAlloc.hugeUp u.regs[2]) (pos : 0 < c) (le : c ≤ q+1)
    (hq : q < 16384) :
    Journal.Cert 5 y (fun z => FreeHead (q+1-c) (q+1) (q+1-c) z ∧ z.ram = y.ram) := by
  have sz : y.regs[13] = bump (c * 0x200000) := h.size.trans eq.symm
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba1c rfl Mx.unchanged)
    with [sz,Direct.Form.neg64,ProcRecovery.neg64,negFst]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba1f rfl Mx.unchanged)
    with [h.bx,Form.add64,Form.add_value,negFst]
  all_goals try first | exact True.intro | (simp [noGuard,Form.add64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20ba22 rfl Mx.unchanged)
    0x20ba4e 0x20ba24 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20ba24)
    (by first | (rw [noCarryA pos le hq]; rfl) | (rw [noCarryB pos le hq]; rfl) | simp [StatusFlags.ofRFLAGS_store,negFst,noCarryA pos le hq,noCarryB pos le hq]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba24 rfl Mx.unchanged)
    with [Form.xor32X,Direct.PrepCert.Form.xor32X,BitVec.xor_self]
  all_goals try first | exact True.intro | (simp [noGuard,Form.xor32X]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba27 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_⟩,rfl⟩
  · simp [h.sp]
  · simp [h.bp]
  · simp [sz,h.bx,negFst,startA le,startB le]
  · simp [sz,h.bx,negFst,startA le,startB le]
  · simp [h.bx]

theorem Checked.Vm.freeCallJ (h : FreeHead a E p y) :
    Journal.Cert 3 y (FreeCallAt a E p y.ram) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba2a rfl Mx.unchanged) with [h.bp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba2e rfl Mx.unchanged) with [h.page]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.call (Mx.mark _ _ SlotModel.UserAlloc.ip20ba31 rfl Mx.unchanged)
    0x207930 0x20ba36 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  · simp only [h.sp]; exact stack8 (by decide) (by decide)
  · simp only [h.sp]; exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (simp [h.sp,h.bp,h.page,h.start,h.stop]; done) | simp [h.sp]

theorem Checked.Vm.freeNext (pc : y.pc = 0x20ba36) (ax : y.regs[0] = 0)
    (sp : y.regs[4] = 0x123fec0) (bp : y.regs[5] = 0x123ff10)
    (page : y.regs[12] = cursor2M p) (start : y.regs[13] = cursor2M a) (stop : y.regs[3] = cursor2M E)
    (lt : p+1 < E) (hE : E ≤ 16384) :
    Journal.Cert 6 y (fun z => FreeHead a E (p+1) z ∧ z.ram = y.ram) := by
  have jb := cursor2Below (a := p+1) (e := E) (by omega) hE
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba36 rfl Mx.unchanged) with [ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20ba39 rfl Mx.unchanged)
    0x20ba5f 0x20ba3b (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20ba3b) (by simp [StatusFlags.ofRFLAGS_store,jneZero]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba3b rfl Mx.unchanged)
    with [page,Form.addImm32,Form.add_value,inc2M]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba42 rfl Mx.unchanged)
    with [Form.addImm32,Form.add_value]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba49 rfl Mx.unchanged) with [stop,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20ba4c rfl Mx.unchanged)
    0x20ba2a 0x20ba4e (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  apply AvoidCert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · first | (rw [jb]; simp [lt]) | simp [StatusFlags.ofRFLAGS_store,jb,lt]
  all_goals simp [sp,bp,page,start,stop,inc2M]

theorem Checked.Vm.freeLeave (pc : y.pc = 0x20ba36) (ax : y.regs[0] = 0)
    (sp : y.regs[4] = 0x123fec0)
    (page : y.regs[12] = cursor2M p) (start : y.regs[13] = cursor2M a) (stop : y.regs[3] = cursor2M E)
    (ge : E ≤ p+1) (hE : E ≤ 16384) (hp : p+1 ≤ 16384) :
    Journal.Cert 8 y (fun z => z.pc = 0x20ba75 ∧ z.regs[4] = 0x123fec0 ∧ z.regs[0] = cursor2M a ∧
      z.ram = y.ram) := by
  have jb := cursor2Below (a := p+1) (e := E) hp hE
  have nlt : ¬ p+1 < E := by omega
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba36 rfl Mx.unchanged) with [ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20ba39 rfl Mx.unchanged)
    0x20ba5f 0x20ba3b (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20ba3b) (by simp [StatusFlags.ofRFLAGS_store,jneZero]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba3b rfl Mx.unchanged)
    with [page,Form.addImm32,Form.add_value,inc2M]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba42 rfl Mx.unchanged)
    with [Form.addImm32,Form.add_value]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba49 rfl Mx.unchanged) with [stop,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20ba4c rfl Mx.unchanged)
    0x20ba2a 0x20ba4e (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20ba4e)
    (by first | (rw [jb]; simp [nlt]) | simp [StatusFlags.ofRFLAGS_store,jb,nlt]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba4e rfl Mx.unchanged) with [start]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jump (Mx.mark _ _ SlotModel.UserAlloc.ip20ba51 rfl Mx.unchanged)
    0x20ba75 (by decide +kernel) (by decide)
  · first | rfl | simp
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,rfl⟩ <;> simp [sp,start]

end Kernel.Proofs.Registry.PC.Journal
