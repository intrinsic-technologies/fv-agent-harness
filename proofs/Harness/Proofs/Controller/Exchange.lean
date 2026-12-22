import Harness.Proofs.Controller.FirstTurn
import Harness.Proofs.Controller.InputCode
import Harness.Proofs.Controller.ReadSpec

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

variable {ed : Edition} {cfg : Harness.Config} {p w : Cpu a pages}
  {r : ReplyHead} {data : Bytes} {rs : List Signal}

def Exchanges (a : Home) (img : ByteArray) (ed : Edition) (cfg : Harness.Config)
    (seed : Ram) : Prop :=
  let request := Harness.request cfg []
  let frame := Harness.Frame.request request
  ∃ p q, Main img (start a img ed seed) p ed cfg ∧ FirstSend img p q ed cfg [returnPc] ∧
    (∃ c x d raw z, WriteTrace q request (allAtOnce cfg) c x d raw z ∧
      (Harness.send frame ((allAtOnce cfg).map Signal.outcome)).status = .complete) ∧
    ∀ rs c x d raw z, WriteTrace q request rs c x d raw z →
      (Harness.send frame (rs.map Signal.outcome)).status = .complete →
      d ++ z.sent = frame.bytes ∧
      ∃ v w, z.returned = true ∧ Compiled.Cursor sendCode z.state v 0x12c ∧ stepTo v w ∧
        FirstTurn img ed cfg p w

end JobChannel.Controller.Slot2
