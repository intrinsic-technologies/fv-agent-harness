import Harness.Proofs.VmHugeMaps
import Harness.Proofs.HugeMap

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

variable {j : Nat}

theorem hugeMapNext (o : Ordinary r) (h : Here r l root p) (room : Room sp 80)
    (ptr : R r l 4 = sp) (di : R r l 7 = proc slot) (si : R r l 6 = hugeVaAt j)
    (d : BitVec 32) (part : Slice p (encodeCallRel32 d))
    (target : branchTarget p 5 (d.signExtend 64) = 0x207930) (low : (p+5).toNat < 2^32)
    (data : HugeGrowData r k root slot i n) (maps : HugeMaps r k l root slot sp i j)
    (ge : i ≤ j) (lt : j < n) :
    ∃ m, Here r m root (p+5) ∧ HugeMaps r k m root slot sp i (j+1) ∧ R r m 4 = sp ∧ R r m 0 = 0 ∧
      ∀ x, callee x → x ≠ 4 → R r m x = R r l x := by
  have pass : Pushed r l root 0x207930 (down sp 8) (p+5) := by
    rw [←target]
    exact call o h.dest (by change R r l 4 - 8 = _; rw [ptr]; rfl)
      (room.push h.bank 8 (by decide)) d part (by rw [target]; decide)
  have step := pushed h.bank pass
  have bot := room.lo
  have hi := room.hi
  have pos := room.downNat 8 (by decide)
  have da := data.next maps.trail (by omega) ge lt
  obtain ⟨entry,miss⟩ := da.1.low step.trail (by unfold area; omega)
  have arg := (step.other 7 (by decide)).trans di
  have va := (step.other 6 (by decide)).trans si
  obtain ⟨m,t,effect,regs⟩ := user_map_huge_page_valid o step.atEnd step.ptr step.top (room.more 8 (by decide))
    low arg va entry
  have move : Trail r l m (hugeMapMask slot j sp) := by
    apply (step.trail.widen (fun _ e => Or.inl (by unfold localStack; unfold area at e; omega))).trans
    apply t.trail.widen
    rintro y (stk|rest)
    · exact .inl (by unfold localStack at *; omega)
    · exact .inr rest
  refine ⟨m,t.atEnd,⟨hugeVmAppend maps.trail ge move,?_⟩,t.rsp.trans (BitVec.sub_add_cancel _ _),
    t.answer,fun x hx ne => (regs x hx ne).trans (step.other x ne)⟩
  intro v lo high
  by_cases eq : v = j
  · subst v
    exact ⟨l+1,m,p+5,Nat.le_trans maps.trail.order (Nat.le_succ _),Nat.le_refl _,step.atEnd,
      arg,va,t,miss.trans da.2,effect⟩
  · obtain ⟨a,b,ret,x,y,z⟩ := maps.calls v lo (by omega)
    exact ⟨a,b,ret,x,Nat.le_trans y move.order,z⟩

end VmClock
end JobChannel.HTTPS.Agent.Low
