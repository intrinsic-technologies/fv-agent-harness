import Harness.Proofs.ServiceHttpCountStep

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (Environment)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {n k i j : Nat} {h : Fields}
    {xs pre : Bytes} {bs : List Bytes} {env : Environment σ}
    {ys : Bytes} {c : UInt8} {b : Option UInt8}

omit [Bindings] in
theorem completeByte (one : OneByte xs bs (some c) ys) (pre : Bytes) (n k : Nat)
    (more : List Bytes) :
    complete pre (data (n+1) ⟨xs,bs ++ more,k⟩) =
      complete (pre ++ [c]) (data n ⟨ys,more,k⟩) := by
  rw [data,one]
  simp only [Option.map_some]
  cases data n ⟨ys,more,k⟩ with
  | none => rfl
  | some p =>
    obtain ⟨raw,u⟩ := p
    simp [complete]

omit [Bindings] in
theorem bodyOutputByte (one : OneByte xs bs (some c) ys) (pre : Bytes) (n k : Nat)
    (more : List Bytes) :
    bodyOutput pre (data (n+1) ⟨xs,bs ++ more,k⟩) =
      bodyOutput (pre ++ [c]) (data n ⟨ys,more,k⟩) := by
  apply Prod.ext
  · exact completeByte one pre n k more
  rw [data,one]
  simp only [Option.map_some]
  cases data n ⟨ys,more,k⟩ with
  | none => rfl
  | some pair => cases pair; rfl

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
