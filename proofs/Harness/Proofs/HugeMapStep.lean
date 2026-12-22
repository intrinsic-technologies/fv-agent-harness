import Harness.Proofs.HugeMapData
import Harness.Proofs.HugeOffsets
import Harness.Proofs.HugeOps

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

structure HugeZeroRegs (r : KernelRun) (k : Nat) (s : Fin 16) (i : Nat) (sp : Word) (j : Nat) : Prop where
  ptr : R r k 4 = sp
  bx : R r k 3 = num i
  r14 : R r k 14 = c6iMetalLayout.slotPml4 s + 0x23000
  r15 : R r k 15 = proc s
  r12 : R r k 12 = hugePhys s i
  r13 : R r k 13 = hugeCursor j

theorem hugeZeroCall (o : Ordinary r) (h : Here r k root 0x207a20)
    (room : Room sp 16) (regs : HugeZeroRegs r k slot i sp n) :
    Walk r k (k+3) root 0x206f40 (localStack sp) ∧
    Contains (M r (k+3)) (down sp 8) 0x207a30 ∧
    R r (k+3) 7 = hugePhys slot i + num (4096*n) ∧
    HugeZeroRegs r (k+3) slot i (down sp 8) n := by
  have a : Put r k root 0x207a24 7 (R r k 12 + (R r k 13 <<< 0) + 0) := put h.bank
    (Channel.lea64Step o h.dest 0x4b (by decide) 7 (.sib 12 (some 13) 0 .none) (by decide)
      rfl rfl bytes207a20)
  have b : Put r (k+1) root 0x207a2b 7 (R r (k+1) 7 + 4096) := put a.atEnd.bank
    (hugeAddImm o a.atEnd.dest 0x48 0xc7 4096 (by decide) rfl rfl bytes207a24)
  have pos : R r (k+2) 4 - 8 = down sp 8 := by
    rw [b.other 4 (by decide),a.other 4 (by decide),regs.ptr]; rfl
  have pass : Pushed r (k+2) root 0x206f40 (down sp 8) 0x207a30 :=
    call o b.atEnd.dest pos (room.push b.atEnd.bank 8 (by decide)) 0xfffff510 bytes207a2b (by decide)
  have c := pushed b.atEnd.bank pass
  have lo := room.lo
  refine ⟨⟨c.atEnd,(a.trail.trans b.trail).before (c.trail.widen ?_)⟩,c.top,?_,c.ptr,?_,?_,?_,?_,?_⟩
  · unfold area localStack; rw [room.downNat 8 (by decide)]; omega
  · rw [c.other 7 (by decide),b.val,a.val,regs.r12,regs.r13,BitVec.shiftLeft_zero,
      show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x]
    exact hugeCursorPtr _ _
  · rw [c.other 3 (by decide),b.other 3 (by decide),a.other 3 (by decide),regs.bx]
  · rw [c.other 14 (by decide),b.other 14 (by decide),a.other 14 (by decide),regs.r14]
  · rw [c.other 15 (by decide),b.other 15 (by decide),a.other 15 (by decide),regs.r15]
  · rw [c.other 12 (by decide),b.other 12 (by decide),a.other 12 (by decide),regs.r12]
  · rw [c.other 13 (by decide),b.other 13 (by decide),a.other 13 (by decide),regs.r13]

theorem hugeZeroBody (o : Ordinary r) (h : Here r k root 0x206f40)
    (map : Direct.Mapped r k root) (pg : PhysPage (M r k) (hugePhys slot i + num (4096*n)))
    (room : Room sp 8) (regs : HugeZeroRegs r k slot i sp n)
    (di : R r k 7 = hugePhys slot i + num (4096*n)) (top : Contains (M r k) sp 0x207a30) :
    ∃ l, l = k+2060 ∧
      Walk r k l root 0x207a30 (fun y => localStack sp y ∨ area (hugePhys slot i + num (4096*n)) 4096 y) ∧
      HugeZeroRegs r l slot i (sp+8) n ∧ Zeroed (M r l) (hugePhys slot i + num (4096*n)) 4096 := by
  obtain ⟨run,ptr,zero,_,keep⟩ := kzero_page o h map pg di regs.ptr room top (by decide)
  exact ⟨_,rfl,run,⟨ptr,(keep 3 (by decide) (by decide) (by decide)).trans regs.bx,
    (keep 14 (by decide) (by decide) (by decide)).trans regs.r14,
    (keep 15 (by decide) (by decide) (by decide)).trans regs.r15,
    (keep 12 (by decide) (by decide) (by decide)).trans regs.r12,
    (keep 13 (by decide) (by decide) (by decide)).trans regs.r13⟩,zero⟩

theorem hugeZeroNext (o : Ordinary r) (h : Here r k root 0x207a30) (lt : n < 512)
    (regs : HugeZeroRegs r k slot i sp n) :
    Walk r k (k+3) root (if n+1 < 512 then 0x207a20 else 0x207a40) noWrite ∧
    HugeZeroRegs r (k+3) slot i sp (n+1) := by
  have a : Put r k root 0x207a37 13 (R r k 13 + 4096) := put h.bank
    (hugeAddImm o h.dest 0x49 0xc5 4096 (by decide) rfl rfl bytes207a30)
  obtain ⟨cmp,hf⟩ := Channel.cmp64Imm32Step o a.atEnd.dest 0x49 0xfd 0x1ff000
    (by decide) rfl rfl bytes207a37
  have b : Keep r (k+1) root 0x207a3e := keep a.atEnd.bank cmp
  have next : R r (k+1) 13 = hugeCursor (n+1) := by rw [a.val,regs.r13,hugeCursorNext]
  have flag : cc (stage r (k+2)) 2 = decide (n+1 < 512) := by
    change flags _ = cmpSpec (R r (k+1) 13) (0x1ff000 : Word) at hf
    rw [cc,hf,next,condHolds_2,Refine.cmpSpec_CF,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact hugeCursorTest n lt
  have c : Keep r (k+2) root (if n+1 < 512 then 0x207a20 else 0x207a40) := by
    have br := keep b.atEnd.bank (cond8 o b.atEnd.dest 2 0xe0 _ flag bytes207a3e (by decide))
    by_cases more : n+1 < 512
    · rw [ite_eq_left more]; rw [decide_eq_true more] at br; exact br
    · rw [ite_eq_right more]; rw [decide_eq_false more] at br; exact br
  refine ⟨⟨c.atEnd,(a.trail.trans b.trail).trans c.trail⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [c.regs,b.regs,a.other 4 (by decide),regs.ptr]
  · rw [c.regs,b.regs,a.other 3 (by decide),regs.bx]
  · rw [c.regs,b.regs,a.other 14 (by decide),regs.r14]
  · rw [c.regs,b.regs,a.other 15 (by decide),regs.r15]
  · rw [c.regs,b.regs,a.other 12 (by decide),regs.r12]
  · rw [c.regs,b.regs,next]

theorem hugeZeroStep (o : Ordinary r) (h : Here r k root 0x207a20)
    (map : Direct.Mapped r k root) (pg : PhysPage (M r k) (hugePhys slot i + num (4096*n)))
    (room : Room sp 16) (lt : n < 512) (regs : HugeZeroRegs r k slot i sp n) :
    ∃ l, l = k+2066 ∧ Walk r k l root (if n+1 < 512 then 0x207a20 else 0x207a40)
      (fun y => localStack sp y ∨ area (hugePhys slot i + num (4096*n)) 4096 y) ∧
    HugeZeroRegs r l slot i sp (n+1) ∧ Zeroed (M r l) (hugePhys slot i + num (4096*n)) 4096 := by
  obtain ⟨a,top,di,pre⟩ := hugeZeroCall o h room regs
  have hi := room.hi
  have low : ∀ y, localStack sp y → y < 0x1600000 := by unfold localStack; omega
  obtain ⟨l,len,b,post,zero⟩ := hugeZeroBody o a.atEnd (mappedLow map a.trail low)
    (pg.move (a.trail.high low)) (room.more 8 (by decide)) pre di top
  rw [show down sp 8 + 8 = sp from BitVec.sub_add_cancel _ _] at post
  obtain ⟨c,out⟩ := hugeZeroNext o b.atEnd lt post
  have pg' := pg.move (a.trail.high low)
  have after : PhysPage (M r l) (hugePhys slot i + num (4096*n)) := by
    refine ⟨pg'.lo,pg'.hi,pg'.align,?_⟩
    intro j hj
    rw [zero j hj]; rfl
  refine ⟨l+3,by omega,⟨c.atEnd,?_⟩,out,zero.move after (by decide)
    (c.trail.high (fun _ z => False.elim z))⟩
  apply Trail.after _ c.trail
  apply (a.trail.widen (fun _ z => Or.inl z)).trans
  apply b.trail.widen
  rintro y (hit|hit)
  · left
    unfold localStack at *
    rw [room.downNat 8 (by decide)] at hit
    omega
  · exact .inr hit

end VmClock
end JobChannel.HTTPS.Agent.Low
