import Harness.Proofs.VmFrames
import Harness.Proofs.PipeReturnValues
import Harness.Proofs.TrapOps
import Harness.Proofs.VmUnmap
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple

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

structure AnonFrame (r : KernelRun) (k l : Nat) (root p sp : Word) : Prop
    extends Walk r k l root p (localStack sp) where
  ptr : R r l 4 = down sp 8
  saved : Contains (M r l) (down sp 8) (R r k 5)

theorem openAnon (o : Ordinary r) (h : Here r k root p)
    (room : Room sp 8) (ptr : R r k 4 = sp)
    (b0 : Slice p [0x55]) (b1 : Slice (p+1) [0x48,0x89,0xe5]) :
    AnonFrame r k (k+2) root (p+1+3) sp ∧
    ∀ j, j ≠ 4 → j ≠ 5 → R r (k+2) j = R r k j := by
  have pos : R r k 4 - 8 = down sp 8 := by rw [ptr]; rfl
  have u : Pushed r k root (p+1) (down sp 8) (R r k 5) :=
    push o h.dest pos (room.push h.bank 8 (by decide)) 0x55 (by unfold PushOpcode; decide) b0
  have a := pushed h.bank u
  have b : Put r (k+1) root (p+1+3) 5 (R r (k+1) 4) :=
    put a.atEnd.bank (Channel.mov64RRStep o a.atEnd.dest 0x48 0xe5 (by decide) rfl b1)
  have t : Trail r k (k+1) (localStack sp) := a.trail.widen (by
    have := room.lo
    unfold area localStack; rw [room.downNat 8 (by decide)]; omega)
  refine ⟨⟨⟨b.atEnd,t.after b.trail⟩,(b.other 4 (by decide)).trans a.ptr,
    a.top.move b.trail.below⟩,?_⟩
  intro j x y
  rw [b.other j y,a.other j x]

theorem AnonFrame.next (h : AnonFrame r k l root p sp) (dest : Here r n root q)
    (tr : Trail r l n noWrite) (ptr : R r n 4 = R r l 4) : AnonFrame r k n root q sp :=
  ⟨⟨dest,h.trail.after tr⟩,ptr.trans h.ptr,h.saved.move tr.below⟩

theorem rejectAnon (o : Ordinary r) (h : AnonFrame r k l root p sp)
    (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32)
    (b0 : Slice p [0x48,0xc7,0xc0,0xea,0xff,0xff,0xff])
    (b1 : Slice (p+7) [0x5d]) (b2 : Slice (p+7+1) [0xc3]) :
    Returned r k (l+3) root ret sp invalid (localStack sp) := by
  have a : Put r l root (p+7) 0 invalid := put h.atEnd.bank
    (Trap.mov64Imm32Step o h.atEnd.dest 0x48 0xc0 (by decide) rfl rfl 0xffffffea b0)
  have po : Popped r (l+1) root (p+7+1) (down sp 8) 5 (R r k 5) :=
    pop o a.atEnd.dest ((a.other 4 (by decide)).trans h.ptr) (h.saved.move a.trail.below)
      0x5d (by unfold PopOpcode; decide) (by decide) b1
  have b := sameWalk a.atEnd.bank po.toNext
  exact retAfter o b.atEnd (h.trail.after (a.trail.trans b.trail))
    (po.ptr.trans (BitVec.sub_add_cancel sp 8)) top low (fun _ e => e.2)
    ((popOther po 0 (by decide) (by decide)).trans a.val) b2

theorem tailAnon (o : Ordinary r) (h : AnonFrame r k l root p sp)
    (d : BitVec 32) (b0 : Slice p [0x5d]) (b1 : Slice (p+1) (0xe9 :: immBytes 32 d))
    (low : (branchTarget (p+1) 5 (d.signExtend 64)).toNat < 2^32) :
    Walk r k (l+2) root (branchTarget (p+1) 5 (d.signExtend 64)) (localStack sp) ∧
    R r (l+2) 4 = sp ∧ R r (l+2) 5 = R r k 5 ∧
    ∀ j, j ≠ 4 → j ≠ 5 → R r (l+2) j = R r l j := by
  have po : Popped r l root (p+1) (down sp 8) 5 (R r k 5) :=
    pop o h.atEnd.dest h.ptr h.saved 0x5d (by unfold PopOpcode; decide) (by decide) b0
  have a := sameWalk h.atEnd.bank po.toNext
  have b := keep a.atEnd.bank (jump32 o a.atEnd.dest d b1 low)
  refine ⟨⟨b.atEnd,h.trail.after (a.trail.trans b.trail)⟩,?_,?_,?_⟩
  · exact (b.regs 4).trans (po.ptr.trans (BitVec.sub_add_cancel sp 8))
  · rw [b.regs,popValue po]
  · intro j x y
    rw [b.regs,popOther po j y x]

def unmapEarly (v len : Word) := v.toNat % 4096 ≠ 0 ∨ len = 0
instance (v len : Word) : Decidable (unmapEarly v len) := by unfold unmapEarly; infer_instance

theorem unmapCheck (o : Ordinary r) (h : Here r k root 0x201340)
    (room : Room sp 8) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) :
    if unmapEarly (R r k 6) (R r k 2) then
      ∃ l, Returned r k l root ret sp invalid (localStack sp)
    else
      Walk r k (k+9) root 0x20ba90 (localStack sp) ∧
      ∀ j, j ≠ 0 → R r (k+9) j = R r k j := by
  obtain ⟨a,regs⟩ := openAnon o h room ptr bytes201340 bytes201341
  have b : Put r (k+2) root 0x201347 0 (R r (k+2) 6) := put a.atEnd.bank
    (Channel.mov64RRStep o a.atEnd.dest 0x48 0xf0 (by decide) rfl bytes201344)
  obtain ⟨chg,hz⟩ := shl64Imm8Step o b.atEnd.dest 0x48 0xe0 52 (by decide) rfl rfl bytes201347
  have c : Put r (k+3) root 0x20134b 0 (R r (k+3) 0 <<< 52) := put b.atEnd.bank chg
  have ne : cc (stage r (k+4)) 5 = !(R r (k+3) 0 <<< 52 == 0) := hz (by decide)
  rw [b.val,regs 6 (by decide) (by decide),shiftAligned] at ne
  have bc := b.trail.trans c.trail
  have r4 : R r (k+4) 4 = R r (k+2) 4 := by rw [c.other 4 (by decide),b.other 4 (by decide)]
  by_cases al : (R r k 6).toNat % 4096 = 0
  case neg =>
    rw [ite_eq_left (show unmapEarly (R r k 6) (R r k 2) from Or.inl al)]
    rw [decide_eq_false al] at ne
    have d : Keep r (k+4) root 0x201358 := keep c.atEnd.bank
      (cond8 o c.atEnd.dest 5 11 true ne bytes20134b (by decide))
    exact ⟨_,rejectAnon o (a.next d.atEnd (bc.trans d.trail) ((d.regs 4).trans r4))
      top low bytes201358 bytes20135f bytes201360⟩
  rw [decide_eq_true al] at ne
  have d : Keep r (k+4) root 0x20134d := keep c.atEnd.bank
    (cond8 o c.atEnd.dest 5 11 false ne bytes20134b (by decide))
  obtain ⟨test,z,_⟩ := Channel.test64SelfStep o d.atEnd.dest 0x48 0xd2 (by decide) rfl rfl bytes20134d
  have e : Keep r (k+5) root 0x201350 := keep d.atEnd.bank test
  change cc (stage r (k+6)) 4 = decide (R r (k+5) 2 = 0) at z
  rw [d.regs,c.other 2 (by decide),b.other 2 (by decide),regs 2 (by decide) (by decide)] at z
  have mid := (bc.trans d.trail).trans e.trail
  by_cases zero : R r k 2 = 0
  · rw [ite_eq_left (show unmapEarly (R r k 6) (R r k 2) from Or.inr zero)]
    have f : Keep r (k+6) root 0x201358 := keep e.atEnd.bank
      (cond8 o e.atEnd.dest 4 6 true (z.trans (decide_eq_true zero)) bytes201350 (by decide))
    exact ⟨_,rejectAnon o (a.next f.atEnd (mid.trans f.trail) (by rw [f.regs,e.regs,d.regs,r4]))
      top low bytes201358 bytes20135f bytes201360⟩
  have good : ¬unmapEarly (R r k 6) (R r k 2) := fun bad => bad.elim (· al) zero
  rw [ite_eq_right good]
  have f : Keep r (k+6) root 0x201352 := keep e.atEnd.bank
    (cond8 o e.atEnd.dest 4 6 false (z.trans (decide_eq_false zero)) bytes201350 (by decide))
  obtain ⟨tr,ps,bp,more⟩ := tailAnon o
    (a.next f.atEnd (mid.trans f.trail) (by rw [f.regs,e.regs,d.regs,r4]))
    0xa738 bytes201352 bytes201353 (by decide)
  refine ⟨tr,?_⟩
  intro j x
  by_cases y : j = 4
  · subst j; exact ps.trans ptr.symm
  by_cases u : j = 5
  · subst j; exact bp
  rw [more j y u,f.regs,e.regs,d.regs,c.other j x,b.other j x,regs j y u]

end VmClock
end JobChannel.HTTPS.Agent.Low
