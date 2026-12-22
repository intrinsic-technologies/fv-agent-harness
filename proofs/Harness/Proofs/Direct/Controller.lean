import Harness.Proofs.Controller.ExactJob
import Harness.Spec.Channel.HTTPS.Interface
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.HTTPS
open Controller _root_.JobChannel.Harness

def produced (ch : Traffic.Channel) := ch.received ++ ch.ring.queue.data

end JobChannel.HTTPS

namespace JobChannel.Controller.Slot2
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open scoped JobChannel.Broker.Linked.Binary.Slot3
open Dispatch

def Reached (a : Home) (ed : Edition) (seed : Ram) (n : Nat) : Prop :=
  ∃ p, Steps (start a (Built.image ed) ed seed) p n

end JobChannel.Controller.Slot2
