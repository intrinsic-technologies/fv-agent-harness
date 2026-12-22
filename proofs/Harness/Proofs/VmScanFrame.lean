import Harness.Proofs.VmScanSpec
import Harness.Proofs.VmScanFlags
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
variable {m : Nat}

structure ScanFrame (r : KernelRun) (k l : Nat) (slot : Fin 16) (sp ret : Word) : Prop
    extends MmapFrame r k l slot sp ret where
  room : Room sp 88
  mode : D r l (down sp 60) 32 = 0
  addr : D r l (down sp 72) 64 = R r k 6
  len : D r l (down sp 80) 64 = R r k 2

theorem scanLoadEq (room : Room sp 88) (above : Above (M r m) (M r l) (down sp i))
    {j : Nat} (le : j ≤ i) (bd : i ≤ 88) (ok : n/8 ≤ j) :
    D r m (down sp j) n = D r l (down sp j) n := by
  have a := room.downNat i bd
  have b := room.downNat j (by omega)
  have bot := room.lo
  have top := room.hi
  apply loadEq
  intro v lt
  apply above
  · rw [Pipes.small_add (by omega)]; omega
  · rw [Pipes.small_add (by omega)]; omega

theorem ScanFrame.advance (f : ScanFrame r k l slot sp ret) (above : Above (M r m) (M r l) (down sp 88))
    (ps : R r m 4 = down sp 88) (bp : R r m 5 = R r l 5) : ScanFrame r k m slot sp ret :=
  ⟨f.toMmapFrame.advance f.room above ps bp,f.room,
    (scanLoadEq f.room above (by decide) (by decide) (by decide)).trans f.mode,
    (scanLoadEq f.room above (by decide) (by decide) (by decide)).trans f.addr,
    (scanLoadEq f.room above (by decide) (by decide) (by decide)).trans f.len⟩

theorem ScanFrame.move (f : ScanFrame r k l slot sp ret) (tr : Trail r l m noWrite)
    (ps : R r m 4 = R r l 4) (bp : R r m 5 = R r l 5) : ScanFrame r k m slot sp ret :=
  f.advance (Above.plain tr.below) (ps.trans f.ptr) bp

theorem scanInit (o : Ordinary r) (a : AnonArgs r k l root 0x20b80c slot sp ret)
    (room : Room sp 88) (nz : R r k 2 ≠ 0) (ok : baseScan (R r k 2) (R r k 8)) :
    Walk r k (l+6) root 0x20b830 (localStack sp) ∧ ScanFrame r k (l+6) slot sp ret ∧
    R r (l+6) 3 = vaAt 8192 ∧ R r (l+6) 15 = num (4096 * unmapPages (R r k 2)) ∧
    0 < unmapPages (R r k 2) ∧ unmapPages (R r k 2) ≤ 512 := by
  have p := room.downNat 60 (by decide)
  have q := room.downNat 72 (by decide)
  have t := room.downNat 80 (by decide)
  have bot := room.lo
  have hi := room.hi
  have b := scanSaveMode (a := down sp 60) o a.atEnd (by
    rw [a.bp]; simp only [down,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (.inr (by have := room.floor; omega))
  have c := scanSaveAddr (a := down sp 72) o b.atEnd (by
    rw [b.regs,a.bp]; simp only [down,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (room.more 72 (by decide)).loc
  have d : Put r (l+2) root 0x20b81e 3 0x102000000 := put c.atEnd.bank
    (Dispatch.mov64Imm64Step o c.atEnd.dest 0x48 0xbb (by decide) (by unfold MovImmOpcode; decide)
      0x102000000 bytes20b814)
  have e := scanSaveLen (a := down sp 80) o d.atEnd (by
    rw [d.other 5 (by decide),c.regs,b.regs,a.bp]; simp only [down,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (room.more 80 (by decide)).loc
  have g : Put r (l+4) root 0x20b829 15 (R r (l+4) 13 + 4095) := put e.atEnd.bank
    (Channel.lea64Step o e.atEnd.dest 0x4d (by decide) 7 (.base 13 (.d32 4095))
      (by decide) rfl rfl bytes20b822)
  have z : Put r (l+5) root 0x20b830 15 (R r (l+5) 15 &&& 0xfffffffffffff000) :=
    put g.atEnd.bank (Trap.and64Imm32Step o g.atEnd.dest 0x49 0xe7 0xfffff000
      (by decide) rfl rfl bytes20b829)
  have last := g.trail.trans z.trail
  have step := (d.trail.before e.trail).after last
  have mid := c.trail.join step
  have tr := b.trail.join mid
  have above : Above (M r (l+6)) (M r l) (down sp 56) := by
    intro x lo lim
    apply tr.byte x (.inl lim)
    have := room.downNat 56 (by decide)
    unfold area
    omega
  have later : Above (M r (l+6)) (M r (l+1)) (down sp 60) := by
    intro x lo lim
    apply mid.byte x (.inl lim)
    unfold area
    omega
  have after : Above (M r (l+6)) (M r (l+2)) (down sp 72) := by
    intro x lo lim
    apply step.byte x (.inl lim)
    unfold area
    omega
  have bd := ok.1
  unfold hugePageSize at bd
  have valid : unmapValid 0x100000000 (R r k 2) :=
    ⟨by decide,nz,by unfold inWindow; decide,by change 0x100000000 + _ ≤ _; omega⟩
  have round := roundRange valid
  have sz : R r (l+3) 13 = R r k 2 := by rw [d.other 13 (by decide),c.regs,b.regs,a.len]
  refine ⟨⟨z.atEnd,a.trail.trans (tr.widen (by unfold area localStack; omega))⟩,
    ⟨⟨?_,?_,a.saved.above (Nat.le_refl _) above,?_⟩,room,?_,?_,?_⟩,?_,?_,round.2.2.2,?_⟩
  · rw [z.other 4 (by decide),g.other 4 (by decide),e.regs,d.other 4 (by decide),c.regs,b.regs,a.ptr]
  · rw [z.other 5 (by decide),g.other 5 (by decide),e.regs,d.other 5 (by decide),c.regs,b.regs,a.bp]
  · have := room.downNat 48 (by decide)
    have := room.downNat 56 (by decide)
    exact a.words.above (fun x lo lim => above x (by omega) lim)
  · rw [scanLoadEq (n := 32) (j := 60) room later (by decide) (by decide) (by decide),b.val,a.mode,
      fixedArg,ite_eq_right ok.2]; rfl
  · rw [scanLoadEq (n := 64) (j := 72) room after (by decide) (by decide) (by decide),c.val,b.regs,a.addr]
  · rw [scanLoadEq (n := 64) (j := 80) (i := 88) room (Above.plain last.below)
      (by decide) (by decide) (by decide),e.val,sz]
  · rw [z.other 3 (by decide),g.other 3 (by decide),e.regs,d.val]; rfl
  · rw [z.val,g.val,e.regs,sz,round.2.1]
  · unfold unmapPages; omega

end VmClock
end JobChannel.HTTPS.Agent.Low
