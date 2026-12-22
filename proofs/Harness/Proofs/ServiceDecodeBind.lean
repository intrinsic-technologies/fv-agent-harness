import Harness.Proofs.ServiceDecodeSelected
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

variable [Separate σ] {n : Nat}

theorem InReply.fieldStore {value : BitVec 32} (p : InReply s t i n)
    (w : PutBlock t u j x value)
    (loc : 0x1008a7744 ≤ x.toNat ∧ x.toNat + 4 ≤ 0x100de79a4 ∧
      (x.toNat + 4 ≤ 0x1008a7750 ∨ 0x1008a7764 ≤ x.toNat)) :
    InReply s u j n ∧ Changed t.external u.external (SpanAt x 4) ∧
      memLoad u.external x 32 = value := by
  refine ⟨p.put w (by omega) (by unfold ReplyLocal SpanAt; intros; omega),?_,?_⟩
  · rw [w.mem]; exact change _ _ _ (by omega)
  · rw [w.mem]
    exact p.loaded.self (s := t) _ _ (.inr (.inr (.inl ⟨loc.1,loc.2.1⟩))) (by decide) (by decide)

def BindFields (i : Nat) :=
  (0x1008a7748 ≤ i ∧ i < 0x1008a774c) ∨ (0x100de7770 ≤ i ∧ i < 0x100de7778)

end JobChannel.HTTPS.Agent.ServiceElf.Decode
