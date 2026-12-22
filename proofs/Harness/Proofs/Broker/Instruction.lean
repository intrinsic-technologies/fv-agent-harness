import Harness.Proofs.Broker.Region

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ToolsArgs
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer

structure Instruction (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] where
  off : Nat
  raw : Bytes
  pre : X86.State σ → Prop
  effect : X86.State σ → Effect
  step : StepEffect pre (codeRange (pcAt off) raw) effect
  writes : StepExact pre (codeRange (pcAt off) raw) effect

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

def certifyAt (off : Nat) (raw : Bytes) {p : X86.State σ → Prop} {op : X86.State σ → Effect}
    (step : StepEffect p (codeRange (pcAt off) raw) op)
    (writes : StepExact p (codeRange (pcAt off) raw) op) : Instruction σ :=
  ⟨off,raw,p,op,step,writes⟩

end JobChannel.HTTPS.Agent.ToolsArgs
