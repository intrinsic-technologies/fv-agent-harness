import Harness.Proofs.Controller.ReadSteps

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {pipe : Harness.Pipe} {rs : List Signal} {out : Harness.Transfer} {z : Stop σ}
variable {r : ReplyHead} {ed : Edition} {cfg : Harness.Config}
variable [Separate σ]

structure ReadPlan where
  consumed : Bytes
  pending : Bytes
  rest : List Harness.Outcome
  action : ReadAction

def ReplyHead.plan (r : ReplyHead) (data : Bytes) (rs : List Harness.Outcome) : ReadPlan :=
  let first := Harness.transfer r.bytes rs
  if r.action first.status = .pull then
    let second := Harness.transfer data first.rest
    ⟨first.sent ++ second.sent, second.pending, second.rest, bodyAction second.status⟩
  else ⟨first.sent, first.pending, first.rest, r.action first.status⟩

structure ReadResult (img : ByteArray) (s a : X86.State σ) (d data : Bytes)
    (x : Word) (prior : Bytes) (z : Stop σ) (t : X86.State σ) (out : ReadPlan) : Prop where
  consumed : prior ++ z.sent = out.consumed
  pending : z.pending = out.pending
  rest : z.unused.map Signal.outcome = out.rest
  endState : ReadEnd img s a d data x z t out.action

end JobChannel.Controller
