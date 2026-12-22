import Harness.Proofs.VmHugeMapCalls
import Harness.Proofs.VmMmapFrame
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

variable {j m u : Nat}

theorem hugeMmapCall (o : Ordinary r) (room : Room sp 168)
    (f : MmapFrame r u l slot sp ret) (data : HugeGrowData r k root slot i n)
    (maps : HugeMaps r k l root slot (down sp 88) i j) (ge : i ≤ j) (lt : j < n)
    (a : Put r l root (p+4) 7 (proc slot)) (b : Put r (l+1) root (p+4+3) 6 (hugeVaAt j))
    (d : BitVec 32) (b2 : Slice (p+4+3) (encodeCallRel32 d))
    (target : branchTarget (p+4+3) 5 (d.signExtend 64) = 0x207930) (low : (p+4+3+5).toNat < 2^32)
    (b3 : Slice (p+4+3+5) [0x48,0x85,0xc0])
    (branch : ∀ {v}, Here r v root (p+4+3+5+3) → cc (stage r v) 5 = false → Keep r v root q) :
    ∃ m, Here r m root q ∧ HugeMaps r k m root slot (down sp 88) i (j+1) ∧
      MmapFrame r u m slot sp ret ∧ (∀ x, callee x → x ≠ 4 → R r m x = R r l x) := by
  have pre := a.trail.trans b.trail
  obtain ⟨m,atTest,run,ptr,ok,regs⟩ := hugeMapNext o b.atEnd (room.more 88 (by decide))
    (by rw [b.other 4 (by decide),a.other 4 (by decide),f.ptr])
    (by rw [b.other 7 (by decide),a.val]) b.val d b2 target low data (maps.post pre) ge lt
  obtain ⟨test,hz,_⟩ := Channel.test64SelfStep o atTest.dest 0x48 0xc0 (by decide) rfl rfl b3
  have c : Keep r m root (p+4+3+5+3) := keep atTest.bank test
  change cc _ 4 = decide (R r m 0 = 0) at hz
  have t := branch c.atEnd (by rw [cc,condHolds_5,←condHolds_4,←cc,hz,decide_eq_true ok]; rfl)
  have post := c.trail.trans t.trail
  have eq (x : BitVec 5) (hx : callee x) (ne : x ≠ 4) : R r (m+2) x = R r l x := by
    have n6 : x ≠ 6 := fun e => absurd (e ▸ hx : callee 6) (by unfold callee; decide)
    have n7 : x ≠ 7 := fun e => absurd (e ▸ hx : callee 7) (by unfold callee; decide)
    rw [t.regs,c.regs,regs x hx ne,b.other x n6,a.other x n7]
  have top := room.downNat 88 (by decide)
  have bot := room.lo
  have earlier := hugeVmAbove maps.trail (show j ≤ Hybrid.hugePages slot from by have := data.bound; omega) (by omega)
  have later := hugeVmAbove (run.post post).trail (show j+1 ≤ Hybrid.hugePages slot from by have := data.bound; omega) (by omega)
  exact ⟨_,t.atEnd,run.post post,f.advance (room.weaken (by decide))
    (fun x lo hi => (later x lo hi).trans (earlier x lo hi).symm)
    (by rw [t.regs,c.regs,ptr]) (eq 5 (by unfold callee; decide) (by decide)),eq⟩

theorem hugeMapsFinish (o : Ordinary r) (h : Here r l root 0x20ba75) (room : Room sp 88)
    (pre : Trail r u k (hugeVmMask slot sp i n)) (f : MmapFrame r u l slot sp ret)
    (maps : HugeMaps r k l root slot (down sp 88) i n) (low : ret.toNat < 2^32)
    (ax : R r l 0 = hugeVaAt i) : Returned r u (l+8) root ret sp (hugeVaAt i) (hugeVmMask slot sp i n) := by
  apply mmapReturn o h _ f.ptr f.words low ax
  apply pre.trans
  apply maps.trail.widen
  rintro y (stk|hit)
  · have := room.downNat 88 (by decide)
    exact .inl (by unfold localStack at *; omega)
  · exact .inr hit

end VmClock
end JobChannel.HTTPS.Agent.Low
