import Harness.Proofs.ServiceMainReject
import Harness.Proofs.ServiceStepsPipe
import Harness.Proofs.ServiceStepsSignals
import Harness.Proofs.ServiceStepsSlot

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Launch.Machine (srcEnd srcAddr dstEnd dstAddr textEnd)
open _root_.JobChannel.Harness
variable [DataModel σ] {root a b : X86.State σ} {key : Option Bytes}
  {loop : Main.Loop} {book : History.State} {bs xs : Bytes} {env : Secure.Environment σ}
  {n d len : Nat}
open Secure (Environment Mixed externalBytes)
open Main (Segment)
variable {disc : Secure.Disclosure σ} {decode : History.Decoder} {wire raw q : Bytes}
  {pc next last : Main.Cursor} {es fs : List (Secure.Event σ)} {p : Port}
  {v : Clock.Reading} {log : Pipes.Tape}

namespace Port

theorem Result.more (r : Result env p s a b t bs)
    (pos : bs.length ≠ 0) (more : p.used t < (p.limit t).toNat) : At t p.top := by
  have h := r.atNext
  rw [r.used,r.limit] at more
  rw [next,ite_eq_right pos,ite_eq_left more] at h
  exact h

end Port

end JobChannel.HTTPS.Agent.ServiceElf.Code
