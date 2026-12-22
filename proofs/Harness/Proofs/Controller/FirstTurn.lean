import Harness.Proofs.Controller.SlotRead
import Harness.Proofs.Controller.Built

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.Controller.Slot2
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open scoped JobChannel.Broker.Linked.Binary.Slot3
variable {a : Home} {live : Present} {m : Slot a live}
  {s t u origin : Cpu a live} {img : ByteArray} {i j n : Nat} {x v : Word} {b d : Bytes}

variable {ed : Edition} {cfg : Harness.Config} {p q r₀ w : Cpu a pages} {seed : Ram}
  {rs : List Signal} {z : Stop (Slot a pages)} {raw : Bytes}

structure FirstTurn (img : ByteArray) (ed : Edition) (cfg : Harness.Config)
    (p q : Cpu a pages) : Prop where
  listening : Listening img q cfg.start
  turn : gpr q 3 = word (Dispatch.initialLeft cfg)
  empty : memLoad q.external seenAddr 32 = 0
  owner : Prompt q ed cfg
  saved : Upper q (driveSP + 24) (savedMain p [returnPc])
  change : Binary.Change p q seenAddr.toNat mainSP.toNat
  input : Receives img q cfg.start

end JobChannel.Controller.Slot2
