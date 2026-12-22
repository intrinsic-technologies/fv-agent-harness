import Harness.Proofs.ProcessService.HighUnpackSpec
import Harness.Proofs.ServiceDecodePartsUnpack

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
  {t u : X86.State σ} {i j : Nat} {x : Word}

theorem Invoke.certUnpack [Separate σ] [StackModel σ] {tab : Table}
    (w : Invoke t u 0x43fb j) (high : HighUnpack) (call : CertStep t u)
    (tabAt : Contains t.external tab) (pos : 0 < i) (lt : i < tab.limit)
    (arg : dword t 7 = BitVec.ofNat 32 i)
    (dst : gpr t 6 = x) (above : (stackPtr t).toNat ≤ x.toNat)
    (top : x.toNat + 80 ≤ 0x103ff0000) (safe : SafeReturn (pcAt j) := by decide) :
    ∃ v, After t v j ((presence (tab.fields i)).setWidth 64) ∧
      Changed t.external v.external (fun l => Spills t 14 l ∨ SpanAt x 80 l) ∧
      (∀ f, tab.fields i = some f → Fields.Grid v.external x f) ∧ CertWalk t v := by
  have := w.spNat
  have := w.depth
  have dst' : gpr u 6 = x := (w.keep 6 (by decide)).trans dst
  have args : Fields.Args u := ⟨w.args,w.constants,w.depth,
    by rw [dst']; omega,by rw [dst']; exact top⟩
  have doc := tabAt.move w.diff (by unfold TableAway Spills; intros; omega)
  have ret : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  obtain ⟨v,r,walk⟩ := high (w.site unpackFound) args
    (by rw [dword,w.keep 7 (by decide)]; exact arg) (doc.object pos lt) (by rw [ret]; exact safe)
  have res : Fields.Result u v (tab.fields i) := r
  have done : Fields.Returned u v (presence (tab.fields i)) ∧
      ∀ f, tab.fields i = some f → Fields.Grid v.external x f := by
    cases eq : tab.fields i with
    | none =>
      rw [eq] at res
      exact ⟨res,by intro f bad; contradiction⟩
    | some f =>
      rw [eq] at res
      rw [Fields.Result] at res
      refine ⟨res.1,?_⟩
      intro g e; cases e; rw [← dst']; exact res.2
  refine ⟨v,w.back done.1.result,?_,done.2,.cons call walk⟩
  refine (w.diff.widen (by intro l h; left; unfold Spills at *; omega)).trans
    (done.1.delta.widen ?_)
  unfold Fields.writes
  rw [dst']
  intro l h
  exact h.imp_left (by unfold Spills; omega)

end JobChannel.HTTPS.Agent.ServiceElf.Decode
