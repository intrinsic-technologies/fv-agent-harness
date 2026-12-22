import Harness.Proofs.ServiceStepsSlot
import Harness.Proofs.ServiceStepsJournal
import Harness.Proofs.ServiceKeyPipes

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
open Secure Slot Main
open Pipes (Tape)
variable [DataModel σ] {a b : X86.State σ} {p : Port} {log : Tape}
  {key : Option Bytes} {decode : History.Decoder} {env : Environment σ}
  {v : Clock.Reading} {bs xs : Bytes}

def AtTick (env : Environment σ) (log : Tape) (i j : Nat)
    (a b : X86.State σ) (signal : Main.Signal) (sched : Main.Schedule) : Prop :=
  ∃ l, i ≤ l ∧ l < j ∧ Slot.Quiet log i l ∧ Slot.Quiet log (l+1) j ∧
    Slot.Binding env log l (.syscall a b) ∧ Main.Stamped sched i j (Main.once l signal)

namespace Port

def marker (p : Port) (b : X86.State σ) (bs : Bytes) : Main.Signal :=
  if bs.length = 0 then .fault (gpr b 0 == 0) else
    if p.fd = 0 then .read bs else .written bs.length

end Port

end JobChannel.HTTPS.Agent.ServiceElf.Code
