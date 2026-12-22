import Harness.Proofs.VmGrowOps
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

structure Maps (r : KernelRun) (k l : Nat) (root : Word) (s : Fin 16) (sp : Word)
    (start stop : Nat) : Prop where
  trail : Trail r k l (vmMask s sp start stop)
  calls : ∀ v, start ≤ v → v < stop → ∃ a b ret, k ≤ a ∧ b ≤ l ∧
    Here r a root 0x2053e0 ∧ R r a 7 = proc s ∧ R r a 6 = vaAt v ∧
    Returned r a b root ret (down sp 8) 0 (mapMask s v (down sp 8)) ∧
    (absent (M r a) s v ↔ absent (M r k) s v) ∧ mapEffect r a b s v (down sp 8)

theorem Maps.start : Maps r k k root slot sp i i :=
  ⟨Trail.refl,fun _ lo hi => False.elim (Nat.not_lt_of_ge lo hi)⟩

theorem Maps.post (a : Maps r k l root slot sp i j) (tr : Trail r l m noWrite) :
    Maps r k m root slot sp i j := by
  refine ⟨a.trail.after tr,?_⟩
  intro v lo hi
  obtain ⟨p,q,ret,le,le',z⟩ := a.calls v lo hi
  exact ⟨p,q,ret,le,Nat.le_trans le' tr.order,z⟩

theorem GrowData.low (data : GrowData r k root slot i n) (tr : Trail r k l (localStack sp))
    (top : sp.toNat ≤ 0x1600000) : GrowData r l root slot i n := by
  have mid : Trail r k l (vmMask slot sp 0 0) := tr.widen (fun _ hit => .inl hit)
  refine ⟨data.bound,data.fixed.of_agree (fixedSame mid (by decide) top),?_⟩
  intro v ge lt
  exact ((data.page v ge lt).low tr (by unfold localStack; omega)).1

theorem mapNext (o : Ordinary r) (h : Here r l root p) (room : Room sp 64)
    (ptr : R r l 4 = sp) (di : R r l 7 = proc slot) (si : R r l 6 = vaAt j)
    (d : BitVec 32) (part : Slice p (encodeCallRel32 d))
    (target : branchTarget p 5 (d.signExtend 64) = 0x2053e0) (low : (p+5).toNat < 2^32)
    (data : GrowData r k root slot i n) (maps : Maps r k l root slot sp i j)
    (ge : i ≤ j) (lt : j < n) :
    ∃ m, Here r m root (p+5) ∧ Maps r k m root slot sp i (j+1) ∧ R r m 4 = sp ∧ R r m 0 = 0 ∧
      ∀ x, callee x → x ≠ 4 → R r m x = R r l x := by
  have pass : Pushed r l root 0x2053e0 (down sp 8) (p+5) := by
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
  obtain ⟨m,t,effect,regs⟩ := user_map_page_valid o step.atEnd step.ptr step.top (room.more 8 (by decide))
    low arg va entry
  have move : Trail r l m (mapMask slot j sp) := by
    apply (step.trail.widen (fun _ e => Or.inl (by unfold localStack; unfold area at e; omega))).trans
    apply t.trail.widen
    rintro y (stk|rest)
    · exact .inl (by unfold localStack at *; omega)
    · exact .inr rest
  refine ⟨m,t.atEnd,⟨vmAppend maps.trail ge move,?_⟩,t.rsp.trans (BitVec.sub_add_cancel _ _),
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
