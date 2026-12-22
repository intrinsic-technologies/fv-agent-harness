import Harness.Proofs.ServiceDecodeArchiveModel
import Harness.Proofs.ServiceDecodeProjectLoop
import Harness.Proofs.ServiceDecodeProjectRoot
import Harness.Proofs.ServiceDecodeSound
import Harness.Proofs.ServiceDecodeFunction

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t : X86.State σ} {book : Archive} {limit a stop : Nat}
  {raw : Bytes} {items : List Item} {chunks : List Bytes} {vs : List Provider.Value}

def output (raw : Bytes) (book : Archive) (limit : Nat) : Bytes × Bytes :=
  match Projection.project (book.table limit) (Controller.owner .primeCounting).model with
  | none => ([],[])
  | some (i,items) => (serialize items, fragment true (book.chunks raw i))

theorem projectStart (q : Core s t 0x3784 raw.length raw.length [])
    (params : Params s raw) (reset : Cleared t.external) (c : Complete t.external raw book limit) :
    Projection.Start s t raw (book.table limit) :=
  ⟨q.toInReply,params.input,params.constants,reset,c.contains,c.lower,
    q.regs.base,q.regs.model,q.regs.out,q.regs.len,q.regs.rows⟩

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
