import Harness.Proofs.Controller.Exchange
import Harness.Proofs.Controller.Feed
import Harness.Proofs.Controller.ReadResult
import Harness.Proofs.Controller.ReadSpec
import Harness.Proofs.Controller.ReadWitness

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

variable {ed : Edition} {cfg : Harness.Config} {p w : Cpu a pages} {sent data : Bytes}

structure Started (img : ByteArray) (ed : Edition) (cfg : Harness.Config)
    (seed : Ram) (p w : Cpu a pages) : Prop where
  turn : FirstTurn img ed cfg p w
  main : Main img (start a img ed seed) p ed cfg
  before : ∃ q c x d raw z v,
    FirstSend img p q ed cfg [returnPc] ∧
    WriteTrace q (Harness.request cfg []) (allAtOnce cfg) c x d raw z ∧
    d ++ z.sent = (Harness.Frame.request (Harness.request cfg [])).bytes ∧
    z.returned = true ∧ Compiled.Cursor sendCode z.state v 0x12c ∧ stepTo v w

theorem Exchanges.started {seed : Ram} (go : Exchanges a img ed cfg seed) :
    ∃ p w : Cpu a pages, Started img ed cfg seed p w := by
  obtain ⟨p,q,main,send,⟨c,x,d,raw,z,trace,ok⟩,every⟩ := go
  obtain ⟨sent,v,w,returned,back,one,turn⟩ := every _ _ _ _ _ _ trace ok
  exact ⟨p,w,turn,main,q,c,x,d,raw,z,v,send,trace,sent,returned,back,one⟩

end JobChannel.Controller.Slot2
