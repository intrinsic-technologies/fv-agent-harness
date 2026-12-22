import Kernel.Proofs.FamilyWait4Case
import Kernel.Proofs.BorrowFormsPollCopy

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition (RetryStack RetrySaves RestoreWords rootAddr Returning)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {a b c : PlatformState} {x y z : View}
  {t : Addr} {i : Fin 16} {D : Addr → Prop} {Q : View → Prop}

def PollExit (i : Fin 16) (t ret : Addr) (x z : View) : Prop :=
  ∃ code, Returned t ret code x z ∧ Frame (outsidePoll i t) x.ram z.ram

def PollKeep (i : Fin 16) (t p : Addr) : Prop := Inputs p ∧ outsidePoll i t p

omit [Kernel.Proofs.NetworkConfig] in
theorem deadline_nat (i : Fin 16) : (deadlineAddr i).toNat = 0x20d210 + 912 * i.val + 768 :=
  field_nat i (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem low_outside (st : Stack t) {p : Addr}
    (range : p.toNat < 0x1208000 ∨ (0x1a00000 ≤ p.toNat ∧ p.toNat < 0xa8000000) ∨
      (t.toNat + 8 ≤ p.toNat ∧ p.toNat < 0x1240000))
    (dl : ∀ k : Fin 16, ¬ (0x20d510 + 912 * k.val ≤ p.toNat ∧ p.toNat < 0x20d510 + 912 * k.val + 8)) :
    outsidePoll i t p := by
  have := st.lo
  have := st.hi
  have dn := deadline_nat i
  refine ⟨⟨?_,?_⟩,fun hit => ?_⟩
  · unfold offStack Window; omega
  · unfold Window; rw [dn]; have := dl i; omega
  · have := UserCopy.Bulk.slot_high hit
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem stack_keep (st : t = 0x123fec8 ∨ t = 0x123fea8) {p : Addr} (hp : RetryStack t p) :
    PollKeep i t p := by
  have s : Stack t := by rcases st with rfl | rfl <;> exact ⟨by decide,by decide⟩
  refine ⟨SysTransition.RetryStack.input st hp,low_outside s (.inr (.inr hp)) fun k h => ?_⟩
  unfold RetryStack at hp
  have := k.isLt
  rcases st with rfl | rfl <;> simp only [BitVec.reduceToNat] at hp <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem restore_poll (st : Stack t) {p : Addr} (hp : RestoreWords p)
    (dl : ∀ k : Fin 16, ¬ (0x20d510 + 912 * k.val ≤ p.toNat ∧ p.toNat < 0x20d510 + 912 * k.val + 8)) :
    PollKeep i t p :=
  ⟨hp.1,low_outside st (.inl (by have := hp.2.1; omega)) dl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem cur_poll (st : Stack t) : Inside (PollKeep i t) 0x20d1f0 4 := by
  obtain ⟨l,h,r⟩ := SysTransition.restore_cur
  refine ⟨l,h,fun p lo hi => restore_poll st (r p lo hi) fun k hk => ?_⟩
  simp only [BitVec.reduceToNat] at lo hi
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem word_poll (st : Stack t) (u : Option (Fin 16)) : Inside (PollKeep i t) (rootAddr u) 8 := by
  obtain ⟨l,h,r⟩ := SysTransition.restore_word u
  refine ⟨l,h,fun p lo hi => restore_poll st (r p lo hi) fun k hk => ?_⟩
  cases u with
  | none => simp only [rootAddr,BitVec.reduceToNat] at lo hi; omega
  | some v =>
    have e := field_nat v (off := 728) (by decide)
    simp only [rootAddr] at lo hi
    rw [e] at lo hi
    have := v.isLt
    have := k.isLt
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem pollReturning (hw : valid w) (st : t = 0x123fec8 ∨ t = 0x123fea8)
    (done : PollExit i t 0x20858a (Direct.HighCert.mask w x) z) (sh : Direct.HighCert.Shadow w z y) :
    Returning t (PollKeep i t) x y := by
  have s : Stack t := by rcases st with rfl | rfl <;> exact ⟨by decide,by decide⟩
  obtain ⟨code,rt,fm⟩ := done
  have fy : Frame (PollKeep i t) x.ram y.ram :=
    SysTransition.shadowFrame hw (fun _ h => h.1) sh (fm.mono fun _ h => h.2)
  refine ⟨sh.pc.trans rt.pc,by rw [sh.regs]; exact rt.sp,?_,
    fy.mono fun _ hp => stack_keep st hp,fy,cur_poll s,word_poll s⟩
  intro j hj mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rw [sh.regs]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rt.bx
  · exact rt.bp
  · exact rt.r12
  · exact rt.r13
  · exact rt.r14
  · exact rt.r15

def RetryPollKept (t : Addr) (i : Fin 16) (p : Addr) : Prop :=
  (p.toNat < 0x1600000 ∨ (0x1a00000 ≤ p.toNat ∧ p.toNat < 0xa8000000)) ∧
  ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000) ∧ outsidePoll i t p

omit [Kernel.Proofs.NetworkConfig] in
theorem retryPollKept_payload (hw : valid w) {p : Addr} (hp : RetryPollKept t i p) : ¬ w.inPayload 3 p := fun key => by
  rw [payload_iff hw] at key
  rcases hp.1 with h | h <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem pollActual {ret : Addr} (hw : valid w) (done : PollExit i t ret (Direct.HighCert.mask w (view a)) z)
    (sh : Direct.HighCert.Shadow w z y)
    (stable : Frame (Resume.StableByte w) y.ram c.cpu.external) :
    Frame (RetryPollKept t i) a.cpu.external c.cpu.external := by
  obtain ⟨_,_,fm⟩ := done
  intro p hp
  have np := retryPollKept_payload hw hp
  exact (stable p (SysTransition.stable_low hw hp.1 hp.2.1)).trans
    ((sh.mem p np).trans ((fm p hp.2.2).trans
      ((Direct.HighCert.Shadow.masked w (view a)).mem p np).symm))

omit [Kernel.Proofs.NetworkConfig] in
theorem retryPollKept_intro (st : Stack t) {p : Addr}
    (range : p.toNat < 0x1208000 ∨ (0x1a00000 ≤ p.toNat ∧ p.toNat < 0xa8000000))
    (dl : ∀ k : Fin 16, ¬ (0x20d510 + 912 * k.val ≤ p.toNat ∧ p.toNat < 0x20d510 + 912 * k.val + 8)) :
    RetryPollKept t i p :=
  ⟨by omega,by omega,low_outside st (range.elim .inl fun h => .inr (.inl h)) dl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem field_kept1 (st : Stack t) (v : Fin 16) {off n : Nat} (lo : 776 ≤ off ∨ off + n ≤ 768)
    (hi : off + n ≤ 912) : Inside (RetryPollKept t i) (fieldAddr v off) n := by
  have e := field_nat v (off := off) (by omega)
  have := v.isLt
  refine ⟨by rw [e]; omega,by rw [e]; omega,fun p plo phi => retryPollKept_intro st (by rw [e] at phi; omega)
    fun k hk => ?_⟩
  have := k.isLt
  rw [e] at plo phi
  omega

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
