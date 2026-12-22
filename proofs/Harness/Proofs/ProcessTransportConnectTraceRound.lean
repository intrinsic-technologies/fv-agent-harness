import Harness.Proofs.ProcessTransportConnectTraceSyn
import Harness.Proofs.ProcessTransportConnectTracePoll
import Harness.Proofs.ProcessTransportConnectPublish

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame
open Kernel.Spec.Guarantees Secure JobChannel.Network.Fixture
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ProcessScrub (CertQuiet ServiceQuiet)
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k t start i : Nat} {cfg : FilterConfig} {z z' : Socket}
    {s u v root : Slot.CPU} {pad : Word} {win : UInt16} {ok : Bool}

theorem Here.beforePoll (h : Here r k t start i cfg z s)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet)
    (tx : TraceSendSegment)
    (atS : ConnectPoint root s pad cfg z 0x36c) :
    LowCut r k t start ∨ ∃ m u y, i < m ∧ Here r k t start m cfg y u ∧ Poll.Preserved z y ∧
      (ConnectBack root u cfg y ∨ (y.phase = .sentSyn ∧ ConnectPoint root u pad cfg y 0x3ac)) := by
  rcases h.connectTick run walk atS with done|⟨l,v,lt,here,choice⟩
  · exact .inl done
  rcases choice with back|send|wait
  · exact .inr ⟨l,v,z,lt,here,.refl z,.inl back⟩
  · have w := send.wait
    have dep := send.depth
    have room := send.room
    obtain ⟨a,win,path,call,_,_,_,args,stamp,seg⟩ := protectedEnterSyn (n := 16) send.frame
      w.access w.reach w.socket w.route w.phase w.size
      (by change globalEnd + 8 ≤ (stackPtr v).toNat; omega)
    rcases here.walk run walk path call.frame.rip with done|⟨o,le,ask⟩
    · exact .inl done
    have high := call.depth
    have active := w.stack call.delta call.lower (call.kept 14 (by decide))
    rcases ask.send run tx call.frame active.toConnectionData stamp args seg
        (by change globalEnd + 152 ≤ (stackPtr a).toNat; omega) with
      done|⟨j,b,ok,hi,reply,res⟩
    · exact .inl done
    rcases reply.connectAfterSyn (win := win) (ok := ok) run walk send call active res with
      done|⟨m,u,last,link,out⟩
    · exact .inl done
    exact .inr ⟨m,u,_,by omega,link,.syn cfg z win ok,out⟩
  · exact .inr ⟨l,v,z,lt,here,.refl z,.inr wait⟩

theorem Here.openingRound (h : Here r k t start i cfg z s)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet)
    (tx : TraceSendSegment) (opening : TracePollOpening)
    (atS : ConnectPoint root s pad cfg z 0x36c) :
    LowCut r k t start ∨ ∃ m u y, i < m ∧ Here r k t start m cfg y u ∧ Poll.Preserved z y ∧
      (ConnectBack root u cfg y ∨ ConnectPoint root u pad cfg y 0x36c) := by
  rcases h.beforePoll run walk tx atS with done|⟨l,v,y,lt,here,same,choice⟩
  · exact .inl done
  rcases choice with exit|⟨syn,point⟩
  · exact .inr ⟨l,v,y,lt,here,same,.inl exit⟩
  have high := point.room
  have depth := point.depth
  rcases here.pollOpening run walk opening point.frame
      (by change globalEnd + 288 ≤ (stackPtr v).toNat; omega) point.wait syn with
    done|⟨j,a,b,z',hi,reply,enter,resp⟩
  · exact .inl done
  rcases reply.connectAfterPoll run walk point enter resp with done|⟨m,u,le,last,out⟩
  · exact .inl done
  exact .inr ⟨m,u,z',by omega,last,same.trans resp.same,out⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
