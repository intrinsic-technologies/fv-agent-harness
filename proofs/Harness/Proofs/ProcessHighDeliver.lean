import Harness.Proofs.ProcessHighDeliverAdvance
import Harness.Proofs.ProcessHighDeliverLink
import Harness.Proofs.ProcessHighDeliverLocated
import Harness.Proofs.HighResponseSpec
import Harness.Proofs.ProcessService.HighHistorySpec
import Harness.Proofs.ServiceHistoryPolicy

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ServiceElf.Transport (CertWalk SafeReturn HighResponse)
open _root_.JobChannel.Harness
open _root_.Harness.Proofs.ReplyHistory (Reached)

namespace Delivery.Replay

variable {state : History.State} {raw bs : Bytes} {pair : Bytes × Bytes}
  {items acc todo : List Item} {fresh : List Bytes} {call : Call}

private theorem inspectMessage (ok : (Item.message bs).valid = true) :
    inspect (.message bs :: todo) fresh = inspect todo fresh := by
  simp only [Item.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [inspect,ite_eq_left ok]

private theorem inspectCall (ok : (Item.call call).valid = true) :
    inspect (.call call :: todo) fresh =
      match remember fresh call.id with
      | none => none
      | some more => inspect todo more := by
  simp only [Item.valid,Call.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have valid : fits argsMax call.args.length ∧ Harness.text call.args = true := ⟨ok.1.2,ok.2⟩
  cases e : remember fresh call.id <;>
    simp only [inspect,e,Bind.bind,Option.bind,guard,valid] <;> rfl

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ]
  {s t : X86.State σ}

theorem certRunItems (text : HighText) (hh : HistoryRun σ)
    (args : Entry .receive s state raw) (fit : raw.length ≤ 0x400000)
    (l : Decode.Loaded s.external) (p : CertProgress s state raw pair items acc todo fresh) :
    Observed s state pair (rest state pair items todo fresh)
      (Eligible state pair items ∧ ∃ ids, inspect todo fresh = some ids) := by
  induction todo generalizing acc fresh with
  | nil =>
    change Observed s state pair (outcome state pair items fresh) (Eligible state pair items) at p
    exact p.weaken (fun ok => ok.1)
  | cons it todo ih =>
    obtain ⟨t,loop⟩ := p
    obtain ⟨a,head⟩ := certTagged loop
    have valid := head.cur.item.ok
    cases it with
    | message b =>
      rw [restMessage valid,inspectMessage valid]
      exact ih (certPayloadStep text hh (certMessage head) args fit l)
    | call c =>
      rw [restCall valid,inspectCall valid]
      rcases certCommand head with ⟨bad,stop⟩ | ⟨ok,u,hu⟩
      · rw [bad]
        refine Observed.skip stop ?_
        rintro ⟨_,ids,eq⟩
        cases eq
      rw [ok]
      exact ih (certPayloadStep text hh hu args fit l)

theorem certContinuation (text : HighText) (hh : HistoryRun σ)
    (h : CertDecodedAt s t state raw pair) (args : Entry .receive s state raw)
    (fit : raw.length ≤ 0x400000) (l : Decode.Loaded s.external) :
    Observed s state pair (deliver state pair.1 pair.2)
      (fits replyMax pair.1.length ∧ ∃ parsed ids, readItems pair.1 = some parsed ∧
        inspect parsed state.seen = some ids ∧ Eligible state pair parsed) := by
  rcases certBatch h with ⟨bad,fail⟩ | ⟨a,parsed,ha⟩
  · exact Observed.skip fail (fun ok => bad ok.1)
  obtain ⟨u,hu⟩ := certInitLoop ha
  have valid : fits replyMax pair.1.length := by rw [ha.wire]; exact ha.valid.2.2.2
  have progress : CertProgress s state raw pair parsed [] parsed state.seen := by
    have pos := ha.valid.1.1
    cases parsed with
    | nil => exact False.elim (Nat.lt_irrefl 0 pos)
    | cons _ _ => exact ⟨u,hu⟩
  have result := certRunItems text hh args fit l progress
  rw [deliver,ite_eq_left valid,ha.parse]
  refine result.weaken ?_
  rintro ⟨_,other,ids,eq,scanned,eligible⟩
  cases eq
  exact ⟨eligible,ids,scanned⟩

end

theorem admitted {h : History.State} {q : Bytes} (ok : (check h q).2 ≠ []) :
    (check h q).1.provider.length < 0x400000 ∧
    (check h q).2.length = (check h q).1.provider.length + providerEnd.length := by
  let valid (result : History.State × Bytes) := result.2 ≠ [] →
    result.1.provider.length < 0x400000 ∧
      result.2.length = result.1.provider.length + providerEnd.length
  have empty : valid (close h) := fun bad => (bad rfl).elim
  suffices valid (check h q) from this ok
  rw [check]
  by_cases first : fits requestMax q.length ∧ Harness.text q = true
  · rw [ite_eq_left first]
    cases splitQuery h q with
    | none => exact empty
    | some result =>
      obtain ⟨projection,bytes⟩ := result
      change valid (if (bytes ++ providerEnd).length ≤ 4 * replyMax then
        (⟨.awaiting,h.turns+1,projection,bytes,h.seen⟩,bytes ++ providerEnd) else close h)
      by_cases fit : (bytes ++ providerEnd).length ≤ 4 * replyMax
      · rw [ite_eq_left fit]
        rw [List.length_append,providerLength] at fit
        change bytes.length + 1960 ≤ 0x400000 at fit
        intro _
        exact ⟨show bytes.length < 0x400000 by omega,List.length_append⟩
      rw [ite_eq_right fit]
      exact empty
  rw [ite_eq_right first]
  exact empty

open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem delivery (response : HighResponse) (history : Decode.HighHistory) (text : HighText)
    {s : ServiceElf.Slot.CPU} (site : Binary.Site code s 0x2bc7)
    (args : Entry .receive s state raw) (l : Decode.Loaded s.external)
    (zero : Decode.Sentinel s.external) (ra : stackTop s = pcAt 0x4aff) :
    Observed s state (Decode.fn raw) (reply Decode.fn state raw)
      (Reached state raw ∧ state.provider.length < 0x400000) := by
  have safe : SafeReturn (stackTop s) := by rw [ra]; decide
  rcases certStart site args l Decode.fn safe with ⟨bad,fail⟩ | ⟨t,a,h⟩
  · exact Observed.skip fail (fun ok => bad ⟨ok.1.1,ok.1.2.1⟩)
  have target : stackTop a = pcAt 0x2c2c := by
    change memLoad a.external (stackPtr a) 64 = _
    rw [h.pushCall.sp,h.pushCall.slot]
  obtain ⟨u,ret,data,path⟩ := response h.site h.args h.ro (h.sentinel zero)
    h.inputBytes h.length (by rw [target]; decide)
  have result := certContinuation text history (h.resume ret data path) args h.size.2 l
  rw [reply,ite_eq_left ⟨h.active,h.size⟩]
  refine result.weaken ?_
  rintro ⟨⟨_,_,fit,parsed,ids,read,examined,more,fragment⟩,small⟩
  exact ⟨fit,parsed,ids,read,examined,more,fragment,small⟩

theorem GuestTest.locate {s t : ServiceElf.Slot.CPU} {n k wire : Nat} {accept : Bool}
    (h : GuestTest s t n k accept) (small : n < 0x400000)
    (size : wire = n + providerEnd.length) : RoomTest s t wire k accept := by
  obtain ⟨x,y,z,start,entry,room,test,path,branch,edge,dest,tail⟩ := h
  refine ⟨x,y,z,start,entry,?_,path,branch,edge,dest,tail⟩
  dsimp only
  rw [room]
  refine ⟨?_,test⟩
  unfold spaceLeft replyMax
  omega

end Delivery.Replay

open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem highDeliver (response : HighResponse) (history : Decode.HighHistory)
    (text : HighText) : HighDeliver := by
  intro s book raw site args loaded zero ra
  obtain ⟨t,body,path,_⟩ := Delivery.Replay.delivery response history text site args loaded zero ra
  exact ⟨t,body,path⟩

theorem highDeliverLocated (response : HighResponse) (history : Decode.HighHistory)
    (text : HighText) : HighDeliverLocated := by
  intro s h q raw site args loaded zero ra ok reached
  obtain ⟨small,size⟩ := Delivery.Replay.admitted ok
  obtain ⟨t,body,path,test⟩ := Delivery.Replay.delivery response history text site args loaded zero ra
  exact ⟨t,body,path,(test ⟨reached,small⟩).locate small size⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
