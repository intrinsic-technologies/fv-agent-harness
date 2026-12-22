import Harness.Proofs.ProcessHighDeliverProtectedAdvance
import Harness.Proofs.ProcessHighDeliverProtectedLink
import Harness.Proofs.ProcessHighDeliverProtectedSpec
import Harness.Proofs.HighResponseProtectedSpec
import Harness.Proofs.ProcessService.HighHistoryProtectedSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ServiceElf.Transport (ProtectedWalk SafeReturn ProtectedResponse)
open _root_.JobChannel.Harness

namespace Delivery.Protected

variable {state : History.State} {raw bs : Bytes} {pair : Bytes × Bytes}
  {items acc todo : List Item} {fresh : List Bytes} {call : Call}

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ]
  {s t : X86.State σ}

theorem runItems (text : ProtectedText) (hh : HistoryRun σ) (args : Entry .receive s state raw) (fit : raw.length ≤ 0x400000)
    (l : Decode.Loaded s.external) (p : ProtectedProgress s state raw pair items acc todo fresh) :
    ProtectedReturns .receive s (rest state pair items todo fresh) := by
  induction todo generalizing acc fresh with
  | nil => exact p
  | cons it todo ih =>
    obtain ⟨t,loop⟩ := p
    obtain ⟨a,head⟩ := certTagged loop
    have valid := head.cur.item.ok
    cases it with
    | message b =>
      rw [restMessage valid]
      exact ih (certPayloadStep text hh (certMessage head) args fit l)
    | call c =>
      rw [restCall valid]
      rcases certCommand head with ⟨bad,stop⟩ | ⟨ok,u,hu⟩
      · rw [bad]; exact stop
      rw [ok]
      exact ih (certPayloadStep text hh hu args fit l)

theorem continuation (text : ProtectedText) (hh : HistoryRun σ) (h : ProtectedDecodedAt s t state raw pair)
    (args : Entry .receive s state raw) (fit : raw.length ≤ 0x400000) (l : Decode.Loaded s.external) :
    ProtectedReturns .receive s (deliver state pair.1 pair.2) := by
  rcases certBatch h with fail | ⟨a,parsed,ha⟩
  · exact fail
  obtain ⟨u,hu⟩ := certInitLoop ha
  have valid : fits replyMax pair.1.length := by rw [ha.wire]; exact ha.valid.2.2.2
  have progress : ProtectedProgress s state raw pair parsed [] parsed state.seen := by
    have pos := ha.valid.1.1
    cases parsed with
    | nil => exact False.elim (Nat.lt_irrefl 0 pos)
    | cons _ _ => exact ⟨u,hu⟩
  have result := runItems text hh args fit l progress
  rw [deliver,ite_eq_left valid,ha.parse]
  exact result

end
end Delivery.Protected

open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem protectedDeliver (response : ProtectedResponse) (history : Decode.ProtectedHistory)
    (text : ProtectedText) : ProtectedDeliver := by
  intro s state raw site args loaded zero ra
  have safe : SafeReturn (stackTop s) := by rw [ra]; decide
  have away : PrivatePC (stackTop s) := by rw [ra]; decide
  rcases Delivery.Protected.certStart site args loaded Decode.fn safe away with fail | ⟨t,a,h⟩
  · exact fail
  have target : stackTop a = pcAt 0x2c2c := by
    change memLoad a.external (stackPtr a) 64 = _
    rw [h.pushCall.sp,h.pushCall.slot]
  obtain ⟨u,ret,data,path⟩ := response h.site h.args h.ro (h.sentinel zero)
    h.inputBytes h.length (by rw [target]; decide) (by rw [target]; decide)
  rw [reply,ite_eq_left ⟨h.active,h.size⟩]
  exact Delivery.Protected.continuation text history (h.resume ret data path) args h.size.2 loaded

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
