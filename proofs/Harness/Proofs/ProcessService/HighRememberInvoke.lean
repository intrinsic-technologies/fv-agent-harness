import Harness.Proofs.ProcessService.HighRememberSpec
import Harness.Proofs.ServiceDecodeProjectRemember

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertStep CertWalk SafeReturn)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {t u : X86.State σ} {i j : Nat} {seen : List Bytes}

theorem Invoke.certRemember [Separate σ] [StackModel σ] {tab : Table}
    (w : Invoke t u 0x45e6 j) (high : HighRemember) (call : CertStep t u)
    (h : Contains t.external tab) (names : Seen t.external seen)
    (arg : dword t 7 = BitVec.ofNat 32 i) (lt : i < tab.limit)
    (safe : SafeReturn (pcAt j) := by decide) :
    match Projection.remember tab i seen with
    | none => ∃ b, After t b j 0 ∧ Changed t.external b.external (RememberChanges t) ∧ CertWalk t b
    | some next => ∃ b, After t b j 1 ∧ Changed t.external b.external (RememberChanges t) ∧
        Seen b.external next ∧ CertWalk t b := by
  have := w.depth
  have := w.spNat
  have := h.bound
  have d : ∀ {b : X86.State σ} {after n}, RememberDone u b seen after n →
      Changed t.external b.external (RememberChanges t) := by
    intro b after n done
    refine (w.diff.widen (by unfold RememberChanges Spills; intros; omega)).trans (done.delta.widen ?_)
    rintro l (sp | slot | ⟨le,slot⟩)
    · left; unfold Spills at *; omega
    · right; left; exact slot
    · right; right
      have := idSlot_nat (i := seen.length) (by omega)
      unfold SpanAt at slot; omega
  have same : (∃ b, RememberDone u b seen seen 0 ∧ CertWalk u b) →
      ∃ b, After t b j 0 ∧ Changed t.external b.external (RememberChanges t) ∧ CertWalk t b := by
    rintro ⟨b,r,walk⟩
    exact ⟨b,w.back r.result,d r,.cons call walk⟩
  have ok : ∀ {next}, (∃ b, RememberDone u b seen next 1 ∧ CertWalk u b) →
      ∃ b, After t b j 1 ∧ Changed t.external b.external (RememberChanges t) ∧
        Seen b.external next ∧ CertWalk t b := by
    rintro next ⟨b,r,walk⟩
    exact ⟨b,w.back r.result,d r,r.names,.cons call walk⟩
  have lookup := (h.string i lt).move (by omega) w.diff (by unfold TableAway Spills; intros; omega)
  unfold Projection.remember
  generalize (tab.row i).string = candidate at lookup ⊢
  have ret : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  have run := high (w.site rememberFound) w.args
    (names.transport w.diff (by unfold Spills; intros; omega))
    (by rw [dword,w.keep 7 (by decide)]; exact arg) (by omega)
    (fun _ => lookup) (by rw [ret]; exact safe)
  split at run
  · next z => rw [ite_eq_left z]; exact ok run
  · next nz =>
    rw [ite_eq_right nz]
    cases candidate with
    | none => exact same run
    | some bs =>
      dsimp only at run ⊢
      split at run
      · next good => rw [ite_eq_left good]; exact ok run
      · next bad => rw [ite_eq_right bad]; exact same run

end JobChannel.HTTPS.Agent.ServiceElf.Decode
