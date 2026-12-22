import Harness.Proofs.VmMmapBranch
import Harness.Proofs.HugeCapacity
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

open Kernel.Spec.PageTable

theorem mmapCapacity (o : Ordinary r) (h : AnonArgs r k l root 0x20b8f0 slot sp ret)
    (room : Room sp 104) (row : HugeData slot (M r k)) :
    AnonArgs r k (l+20) root 0x20b903 slot sp ret ∧
    R r (l+20) 0 = num (hugeBytes slot) ∧ R r (l+20) 3 = 0x200000000 := by
  have a : Put r l root 0x20b8fa 3 0x200000000 := put h.atEnd.bank
    (Dispatch.mov64Imm64Step o h.atEnd.dest 0x48 0xbb (by decide) (by unfold MovImmOpcode; decide)
      0x200000000 bytes20b8f0)
  have fr := h.toMmapFrame.move a.trail (a.other 4 (by decide)) (a.other 5 (by decide))
  have b := fr.arg o a.atEnd bytes20b8fa
  have ps : R r (l+2) 4 - 8 = down sp 96 := by
    rw [b.other 4 (by decide),fr.ptr]
    exact downSub sp 88 8
  have pass : Pushed r (l+2) root 0x207830 (down sp 96) 0x20b903 :=
    call o b.atEnd.dest ps (room.push b.atEnd.bank 96 (by decide)) 0xffffbf2d bytes20b8fe (by decide)
  have c := pushed b.atEnd.bank pass
  have bottom := room.lo
  have p := room.downNat 96 (by decide)
  have q := room.downNat 88 (by decide)
  have mid := a.trail.trans b.trail
  have pre := (h.trail.after mid).trans (c.trail.widen (by unfold area localStack; omega))
  have data := row.preserve (mem' := M r (l+3))
    (fun x hx => pre.byte x (.inl (by omega)) (by unfold localStack; omega))
  obtain ⟨d,save⟩ := user_huge_bytes o c.atEnd c.ptr c.top (room.more 96 (by decide))
    (by decide) ((c.other 7 (by decide)).trans b.val) data
  have pushed : (down (down sp 96) 8).toNat = sp.toNat - 104 := by
    exact (congrArg BitVec.toNat (downSub sp 96 8)).trans (room.downNat 104 (by decide))
  have tr : Trail r (l+3) (l+20) (localStack sp) :=
    d.trail.widen (by unfold area localStack; rw [pushed]; omega)
  have persist : Above (M r (l+20)) (M r l) (down sp 88) := by
    intro x lo hi
    rw [d.trail.byte x (.inl hi) (by unfold area; rw [pushed]; omega)]
    exact (mid.before c.trail).byte x (.inl hi) (by unfold area; omega)
  have eq (j : BitVec 5) (x : j ≠ 0) (y : j ≠ 1) (z : j ≠ 4) (u : j ≠ 7) :
      R r (l+20) j = R r (l+1) j := by
    rw [save j x y z u,c.other j z,b.other j u]
  have pos : R r (l+20) 4 = down sp 88 := by
    rw [d.rsp,←show down sp 88 - 8 = down sp 96 from downSub sp 88 8]
    exact BitVec.sub_add_cancel _ _
  refine ⟨⟨⟨d.atEnd,pre.trans tr⟩,h.toMmapFrame.advance (room.weaken (by decide)) persist pos ?_,
      ?_,?_,?_⟩,d.answer,?_⟩
  · rw [eq 5 (by decide) (by decide) (by decide) (by decide),a.other 5 (by decide)]
  · rw [eq 12 (by decide) (by decide) (by decide) (by decide),a.other 12 (by decide),h.mode]
  · rw [eq 13 (by decide) (by decide) (by decide) (by decide),a.other 13 (by decide),h.len]
  · rw [eq 14 (by decide) (by decide) (by decide) (by decide),a.other 14 (by decide),h.addr]
  · rw [eq 3 (by decide) (by decide) (by decide) (by decide),a.val]

theorem mmapHugeBranch (o : Ordinary r) (a : AnonArgs r k l root 0x20b8f0 slot sp ret)
    (room : Room sp 104) (row : HugeData slot (M r k)) :
    AnonArgs r k (l+23) root (if mapFixed (R r k 8) then 0x20b910 else 0x20b9a4) slot sp ret ∧
    R r (l+23) 0 = num (hugeBytes slot) ∧ R r (l+23) 15 = num (hugeBytes slot) + 0x200000000 ∧
    R r (l+23) 3 = 0x200000000 := by
  obtain ⟨h,cap,bx⟩ := mmapCapacity o a room row
  have b : Put r (l+20) root 0x20b907 15
      (R r (l+20) 0 + (R r (l+20) 3 <<< 0) + 0) := put h.atEnd.bank
    (Channel.lea64Step o h.atEnd.dest 0x4c (by decide) 7 (.sib 0 (some 3) 0 .none)
      (by decide) rfl rfl bytes20b903)
  obtain ⟨c,flag,_⟩ := modeFlag o b.atEnd bytes20b907 ((b.other 12 (by decide)).trans h.mode)
  have d : Keep r (l+22) root (if mapFixed (R r k 8) then 0x20b910 else 0x20b9a4) := by
    by_cases fixed : mapFixed (R r k 8)
    · rw [ite_eq_left fixed]
      exact keep c.atEnd.bank (cond32 o c.atEnd.dest 4 0x94 false
        (flag.trans (decide_eq_false (fun z => z fixed))) bytes20b90a (by decide))
    · rw [ite_eq_right fixed]
      exact keep c.atEnd.bank (cond32 o c.atEnd.dest 4 0x94 true
        (flag.trans (decide_eq_true fixed)) bytes20b90a (by decide))
  have tr := (b.trail.trans c.trail).trans d.trail
  have eq (j : BitVec 5) (x : j ≠ 15) : R r (l+23) j = R r (l+20) j := by
    rw [d.regs,c.regs,b.other j x]
  refine ⟨⟨⟨d.atEnd,h.trail.after tr⟩,h.toMmapFrame.move tr (eq 4 (by decide)) (eq 5 (by decide)),
    (eq 12 (by decide)).trans h.mode,(eq 13 (by decide)).trans h.len,(eq 14 (by decide)).trans h.addr⟩,
    (eq 0 (by decide)).trans cap,?_,(eq 3 (by decide)).trans bx⟩
  simp only [d.regs,c.regs,b.val,cap,bx,BitVec.shiftLeft_zero]
  exact BitVec.add_zero _

end VmClock
end JobChannel.HTTPS.Agent.Low
