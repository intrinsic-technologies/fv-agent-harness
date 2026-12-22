import Harness.Proofs.ServiceHistoryDeliveryLink

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

variable {raw : Bytes} {fn : Decoder} {pair : Bytes × Bytes} {items : List Item} {fresh : List Bytes}
variable {acc todo : List Item} {it : Item} {call : Call} {ch : UInt8}

def rest (state : History.State) (pair : Bytes × Bytes) (items todo : List Item)
    (fresh : List Bytes) : History.State × Bytes :=
  match inspect todo fresh with
  | some ids => outcome state pair items ids
  | none => close state

omit [Bindings] in
theorem restCall (ok : (Item.call call).valid = true) :
    rest state pair items (.call call :: todo) fresh =
      match remember fresh call.id with
      | none => close state
      | some more => rest state pair items todo more := by
  simp only [Item.valid,Call.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have valid : fits argsMax call.args.length ∧ Harness.text call.args = true := ⟨ok.1.2,ok.2⟩
  cases e : remember fresh call.id <;>
    simp only [rest,inspect,e,Bind.bind,Option.bind,guard,valid] <;> rfl

omit [Bindings] in
theorem restMessage (ok : (Item.message bs).valid = true) :
    rest state pair items (.message bs :: todo) fresh = rest state pair items todo fresh := by
  simp only [Item.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [rest,inspect,ite_eq_left ok]; rfl

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
