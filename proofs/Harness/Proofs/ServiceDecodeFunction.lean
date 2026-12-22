import Harness.Proofs.ServiceDecodeResult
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
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

def FunctionData (m : σ) (raw : Bytes) (pair : Bytes × Bytes) : Prop :=
  pair.1 ≠ [] → ∃ answer a stop chunks,
    decode (Controller.owner .primeCounting).model raw = some answer ∧ pair.1 = answer.body ∧
    pair.2 = fragment true chunks ∧ Pieces chunks answer.output ∧ Retained m raw a stop chunks

variable {pair : Bytes × Bytes}

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem FunctionData.empty : FunctionData m raw ([],[]) := fun ne => False.elim (ne rfl)

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem FunctionData.response (d : FunctionData m raw pair) : ResponseData m raw pair.1 := by
  intro ne
  obtain ⟨answer,a,stop,chunks,ok,body,_,pieces,data⟩ := d ne
  exact ⟨answer,a,stop,chunks,ok,body,pieces,data⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem FunctionData.decoded (d : FunctionData m raw pair) :
    History.Decoded (Controller.owner .primeCounting).model raw pair := by
  refine ⟨fun ne => ?_⟩
  obtain ⟨answer,a,stop,chunks,ok,body,frag,pieces,_⟩ := d ne
  refine ⟨answer,ok,body,fun _ nz => ⟨?_,frag.symm ▸ fragment_segments pieces⟩⟩
  intro empty
  rw [empty] at pieces
  cases pieces
  exact nz frag

theorem FunctionData.transport (p : FunctionData m raw pair) (d : Changed m m' P)
    (away : ∀ k, 0x1008a7748 ≤ k → k < 0x100de7778 → ¬ P k) : FunctionData m' raw pair := by
  intro ne
  obtain ⟨answer,a,stop,chunks,ok,body,frag,pieces,data⟩ := p ne
  exact ⟨answer,a,stop,chunks,ok,body,frag,pieces,data.transport d away⟩

theorem FunctionData.history (d : FunctionData s.external raw pair) (ok : pair.1 ≠ [])
    (h : Binary.Site historyCode s 0x3fbe) (args : HistoryArgs s)
    (input : Resident s.external (gpr s 7) raw) (len : raw.length = (dword s 6).toNat)
    [Separate σ] [StackModel σ] :
    ∃ t, HistoryDone s t (if pair.2.length ≤ (dword s 1).toNat then pair.2 else []) := by
  obtain ⟨answer,a,stop,chunks,_,_,frag,_,data⟩ := d ok
  rw [frag]
  simpa only [historyResult,true_and] using direct_history h args data input len

end JobChannel.HTTPS.Agent.ServiceElf.Decode
