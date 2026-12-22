import Harness.Proofs.ServiceDecodeAddStores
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

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {num size tag id data : Nat}

variable [Separate σ] [StackModel σ]

structure AddSuccess (s t ancestor : X86.State σ)
    (num size tag id data : Nat) (xs ys : Bytes) : Prop where
  result : Back s t t.external 1
  delta : Changed s.external t.external (fun j => Spills s 9 j ∨ AddWrites ancestor num j)
  fields : Added ancestor t.external num size tag id data xs ys
  name : if id = 0 then xs = [] else StringRow t.external id xs
  payload : StringRow t.external data ys
  row : num < 8
  cap : size + added id xs ys ≤ 1048576

theorem addSuccess (p : StageReady s t ancestor 0x4951 size tag id data xs ys)
    (h : AddArgs s ancestor num size tag id data xs ys)
    (row : num < 8) (cap : size + added id xs ys ≤ 1048576) :
    ∃ u, AddSuccess s u ancestor num size tag id data xs ys := by
  obtain ⟨a,pa,fields⟩ := addStores p h row
  obtain ⟨b,hb,gb⟩ := x4979 (pa.site stageFound).start
  have pb := pa.later hb (by rw [gb]; rfl) (by rw [gb]; rfl)
  have off : ∀ j, (stackPtr s).toNat ≤ j+48 → j < (stackPtr s).toNat+8 →
      ¬ AddWrites ancestor num j := by
    intro j _ hi w
    have := h.aboveBatch j row w
    omega
  obtain ⟨u,r,d⟩ := addReturn (n := 1) pb off (by rw [dword,gb]; rfl) (by decide)
  have keep : ∀ j, 0x1008a7750 ≤ j → j < 0x100de7770 →
      ¬ (Spills s 9 j ∨ AddWrites ancestor num j) := by
    have := h.room.1
    intro j lo hi w
    rcases w with w | w
    · unfold Spills at w; omega
    · have := h.aboveBatch j row w; omega
  refine ⟨u,?_,d,(r.mem.trans hb.mem).symm ▸ fields,?_,h.payload.transport d keep,row,cap⟩
  · rw [r.mem]; exact r
  · have name := h.name
    split at name
    · next z => rw [ite_eq_left z]; exact name
    · next nz => rw [ite_eq_right nz]; exact name.transport d keep

theorem add_run (site : Binary.Site stageCode s 0x48b6)
    (h : AddArgs s ancestor num size tag id data xs ys) :
    (if num < 8 ∧ size + added id xs ys ≤ 1048576 then
      ∃ u, AddSuccess s u ancestor num size tag id data xs ys
    else AddReject s) := by
  have guard := addGuard site h
  split at guard
  · next full =>
    rw [ite_eq_right (fun h => by omega)]
    exact guard
  · next ok =>
    have := h.count
    have row : num < 8 := by omega
    obtain ⟨t,p,src⟩ := guard
    obtain ⟨v,pv,keyLen,valLen,zero⟩ := addLengths p h src
    obtain ⟨w,pw,key,payload,amt,z⟩ := addAmount pv h keyLen valLen zero
    have cap := addCapacity pw h key payload amt z
    split at cap
    · next valid =>
      rw [ite_eq_left ⟨row,valid⟩]
      obtain ⟨q,pq⟩ := cap
      exact addSuccess pq h row valid
    · next invalid =>
      rw [ite_eq_right (fun h => invalid h.2)]
      exact cap

section
omit [Separate σ] [StackModel σ]

theorem AddSuccess.stagedPayload (h : AddSuccess s t ancestor num size tag id data xs ys) :
    Payload ancestor t.external num ys := by
  obtain ⟨l,ref⟩ := h.payload.reference
  exact ⟨data,l,ref,h.fields.dataField,h.fields.dataLen⟩

theorem AddSuccess.message (h : AddSuccess s t ancestor num size 7 0 data [] ys) :
    Staged ancestor t.external num (.message ys) ∧
      field32 t.external (frameAt ancestor 476) (size + (Item.message ys).encode.length) := by
  refine ⟨.message h.fields.tagField h.fields.idField h.stagedPayload,?_⟩
  have eq : added 0 [] ys = (Item.message ys).encode.length := by
    simp [added,Item.encode,Frame.bytes,Frame.header,le32]
  rw [← eq]; exact h.fields.sizeField

theorem AddSuccess.call {c : Call}
    (h : AddSuccess s t ancestor num size c.tool.tag.toNat id data c.id c.args)
    (present : id ≠ 0) :
    Staged ancestor t.external num (.call c) ∧
      field32 t.external (frameAt ancestor 476) (size + (Item.call c).encode.length) := by
  have name := h.name
  rw [ite_eq_right present] at name
  obtain ⟨l,ref⟩ := name.reference
  refine ⟨.call h.fields.tagField present h.fields.idField h.fields.idLen ref h.stagedPayload,?_⟩
  have eq : added id c.id c.args = (Item.call c).encode.length := by
    simp [added,present,Item.encode,le32]; omega
  rw [← eq]; exact h.fields.sizeField

end
end JobChannel.HTTPS.Agent.ServiceElf.Decode
