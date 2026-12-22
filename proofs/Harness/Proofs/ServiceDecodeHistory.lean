import Harness.Proofs.ServiceDecodeHistoryCopy
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable [Separate σ] [StackModel σ] {lo : Nat} {first : Bool} {parts : List Bytes}

theorem historyLoop (data : Retained s.external raw a stop chunks)
    (chain : Chain s.external raw stop i first lo parts)
    (atRow : LoopHead s bs a i stop)
    (index : if first then i = a+1 else a+1 < i)
    (fit : bs.length + (fragment first parts).length ≤ (dword s 1).toNat) :
    ∃ u, AtHistory s u 0x4089 (bs ++ fragment first parts) := by
  induction chain generalizing bs with
  | nil =>
    simpa only [LoopHead,Nat.lt_irrefl,ite_false,fragment,List.append_nil] using atRow
  | @cons i first low l r j xs advance limit space length inside next start finish rest ih =>
    have := data.upper
    have := data.bound
    have small : i ≤ 65536 := by omega
    have len : ((raw.drop l).take (r-l)).length = r-l := by
      rw [List.length_take,List.length_drop]; omega
    rw [fragment,List.length_append,List.length_append,len] at fit
    have sep : (if first then ([] : Bytes) else [44]).length = if first then 0 else 1 := by
      cases first <;> rfl
    rw [sep] at fit
    rw [LoopHead,ite_eq_left (by omega)] at atRow
    obtain ⟨t,p⟩ := atRow
    obtain ⟨u,q⟩ := historySeparator p small index (by omega)
    obtain ⟨v,w⟩ := historyOffsets q small start finish length (by omega)
    rw [← len] at w
    obtain ⟨z,h,init,base,idx⟩ := historyCopy w (data.slice length inside) (by omega)
      (by rw [List.length_append,sep]; omega)
    have later := historyNext h data small init base idx next limit
    have after : a+1 < j := by split at index <;> omega
    have endState := ih later after (by rw [List.length_append,List.length_append,sep]; omega)
    simpa only [fragment,List.append_assoc] using endState

theorem historyReturn (p : AtHistory s t 0x4089 (fragment true chunks))
    (data : Retained s.external raw a stop chunks) :
    ∃ u, HistoryDone s u (fragment true chunks) := by
  obtain ⟨u,h,g⟩ := x4089 p.toSite.start (p.loaded.read stored_area.2.2)
  have size : memLoad t.external 0x100de7774 32 = _ := p.field (by decide) data.size
  rw [size] at g
  apply (p.later h (by rw [g]; rfl) (by rw [g]; rfl)).finish
  rw [dword,g]
  change ((BitVec.ofNat 32 (fragment true chunks).length).setWidth 64).setWidth 32 = _
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]

def historyResult (raw buf : Bytes) (chunks : List Bytes) (cap : Nat) : Bytes :=
  if raw = buf ∧ (fragment true chunks).length ≤ cap then fragment true chunks else []

theorem direct_history (h : Binary.Site historyCode s 0x3fbe) (args : HistoryArgs s)
    (data : Retained s.external raw a stop chunks)
    (input : Resident s.external (gpr s 7) buf)
    (len : buf.length = (dword s 6).toNat) :
    ∃ t, HistoryDone s t (historyResult raw buf chunks (dword s 1).toNat) := by
  have guard := historyGuard h args data
  unfold historyResult
  split at guard
  · next valid =>
    obtain ⟨u,p,left,right,count,zero⟩ := guard
    have cmp := historyCompare p data input (valid.1.trans len.symm) left right count zero
    split at cmp
    · next same =>
      rw [ite_eq_left ⟨same,valid.2⟩]
      obtain ⟨v,q⟩ := cmp
      have beginLoop := historyIndex q data
      obtain ⟨t,r⟩ := historyLoop data data.entries beginLoop rfl (by
        rw [List.length_nil,Nat.zero_add]; exact valid.2)
      exact historyReturn r data
    · next diff =>
      rw [ite_eq_right (fun h => diff h.1)]
      exact cmp
  · next invalid =>
    rw [ite_eq_right (fun h => invalid ⟨(congrArg List.length h.1).trans len,h.2⟩)]
    exact guard

omit [Separate σ] [StackModel σ] [Bindings] in
theorem decodedHistory {model : Bytes} {answer : Answer}
    (ok : decode model raw = some answer) (objects : Pieces chunks answer.output) (cap : Nat) :
    History.Decoded model raw (answer.body,historyResult raw buf chunks cap) := by
  refine ⟨fun _ => ⟨answer,ok,rfl,?_⟩⟩
  intro _ nz
  change historyResult raw buf chunks cap ≠ [] at nz
  change _ ∧ History.Segment (historyResult raw buf chunks cap) _
  unfold historyResult at nz ⊢
  split
  · next yes =>
    rw [ite_eq_left yes] at nz
    refine ⟨?_,fragment_segments objects⟩
    intro empty
    rw [empty] at objects
    cases objects
    exact nz rfl
  · next no =>
    rw [ite_eq_right no] at nz
    exact False.elim (nz rfl)

end JobChannel.HTTPS.Agent.ServiceElf.Decode
