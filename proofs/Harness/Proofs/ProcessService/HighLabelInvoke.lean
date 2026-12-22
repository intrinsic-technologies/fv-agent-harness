import Harness.Proofs.ProcessService.HighLabelSpec
import Harness.Proofs.ServiceDecodeInvokeStrings
import Harness.Proofs.HighResponseScope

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
  {t u : X86.State σ} {i j : Nat} {opt : Option Bytes}

theorem Invoke.certLabel [Separate σ] [StackModel σ]
    (w : Invoke t u 0x46de j) (high : Checked.HighLabel) (call : CertStep t u)
    (arg : dword t 7 = BitVec.ofNat 32 i) (small : i ≤ 65536)
    (h : MaybeString t.external i opt) (safe : SafeReturn (pcAt j) := by decide) :
    ∃ v, After t v j (labelValue opt (dword t 6).toNat (dword t 2)) ∧
      Changed t.external v.external (Spills t 6) ∧ CertWalk t v := by
  have := w.depth
  have := w.spNat
  have top : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  obtain ⟨v,r,path⟩ := high (w.site labelFound) w.args (by
    rw [dword,w.keep 7 (by decide)]; exact arg) small
    (h.move small w.diff (by unfold TableAway Spills; intros; omega))
    (by rw [top]; exact safe)
  have back := w.back r.result
  rw [dword,dword,w.keep 6 (by decide),w.keep 2 (by decide)] at back
  exact ⟨v,back,(w.diff.widen (by unfold Spills; intros; omega)).trans
    (r.delta.widen (by unfold Spills; intros; omega)),.cons call path⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode
