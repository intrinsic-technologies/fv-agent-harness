import Harness.Proofs.Controller.ReadThrough
import Harness.Proofs.SpecSupport.Network.TCP.Sender
import Harness.Proofs.Controller.Feed
import Harness.Proofs.Controller.ReadResult
import Harness.Proofs.Controller.Exchange
import Harness.Proofs.Controller.ParseExact
import Harness.Proofs.Controller.ParseImage
import Harness.Proofs.Controller.UtfImage
import Harness.Proofs.Controller.PlanReady
import Harness.Proofs.Controller.WholeCommand
import Harness.Proofs.Controller.RecordProgress
import Harness.Proofs.Controller.DriveInstalled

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

open Parsing

theorem driver (ed : Edition) : Dispatch.Driver (Built.image ed) ed :=
  ⟨texts ed,(Built.text ed).before,Built.input ed⟩

end JobChannel.Controller.Slot2
