import Harness.Proofs.ProcessTransportConnectPrepare
import Harness.Proofs.ProcessTransportConnectServicePaths
import Harness.Proofs.ServiceObservableNetworkResume

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter Kernel.Spec.PinnedKernel
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.Fixture ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n t : Nat} {z : Socket} {s : Slot.CPU} {nic : MacAddr}

theorem Linked.configureSetup
    (h : Linked r k n t { Harness.Spec.Deployment.destination.filter with nicMac := nic } z s)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (start : Setup.State s 0x1519)
    (room : globalEnd + 336 ≤ (stackPtr s).toNat)
    (src : Resident s.external accessAddr (mac nic))
    (socket : SocketAt s z) (idle : z.phase = .idle) :
    let cfg := { Harness.Spec.Deployment.destination.filter with nicMac := nic }
    WireFromTls r t ∨ ∃ m v, n < m ∧ Linked r k m t cfg z v ∧
      Setup.Saved s v ∧ Setup.State v 0x155e ∧ Slot.Backed v.external.ram ∧
      globalEnd + 336 ≤ (stackPtr v).toNat ∧ ConnectionData v cfg z := by
  obtain ⟨c,u,path,preserved,atC,call,entry⟩ :=
    setupFromSteps start (.backed (h.backed view)) src rfl
  rcases path.advance h p view forms with done|⟨i,le,link⟩
  · exact .inl done
  have step := ServiceStep.ofStep atC.here (op1559 atC.wide)
    ⟨atC.rip,atC.bank.room⟩ (pinned1559 atC.wide) call.step
    (pos := by change 0 < 5; decide) (flow := by rw [call.rip]; decide)
  rcases link.serviceStep p view forms step (by rw [call.rip]; decide)
      (by rw [call.rip]; decide) with done|⟨j,lo,before⟩
  · exact .inl done
  obtain ⟨hi,delta⟩ := path.stack
  have atCall := socket.keep h.reach.tracked.valid.1 delta (.above (by decide))
  have d := Binary.store call.mem (Nat.le_trans atC.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at d
  have atU := atCall.keep h.reach.tracked.valid.1 d
    (.above (Nat.le_trans (by decide) entry.frame.bank.free.low))
  rcases entry.resume before p (p.simulates view forms) view atU idle atC call
      (by rw [preserved.sp]; exact room) with done|⟨m,v,lt,last,_,saved,state,live,high,data,_⟩
  · exact .inl done
  exact .inr ⟨m,v,by omega,last,preserved.join saved,state,live,high,data⟩

theorem Linked.configurePath
    (h : Linked r k n t { Harness.Spec.Deployment.destination.filter with nicMac := nic } z s)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (ret : SendReturns r t) (start : Setup.State s 0x1519)
    (room : globalEnd + 336 ≤ (stackPtr s).toNat)
    (src : Resident s.external accessAddr (mac nic))
    (socket : SocketAt s z) (idle : z.phase = .idle) :
    let cfg := { Harness.Spec.Deployment.destination.filter with nicMac := nic }
    PollPath r k t cfg (∃ m v z', n < m ∧ Linked r k m t cfg z' v ∧
      Setup.Saved s v ∧ Setup.State v 0x1568 ∧
      z'.streams = z.streams ++ [[]] ∧ z'.q.pending = [] ∧
      (gpr v 0 = 0xffffffff ∨
       (gpr v 0 = 0 ∧ CloseWait v cfg z' ∧ memLoad v.external Global.state 32 = 2))) := by
  rcases h.configureSetup p view forms start room src socket idle with
    done|⟨i,a,lt,next,saved,state,live,high,data⟩
  · exact .cut done
  refine (next.setupConnectPath p view forms ret state live high data idle).bind ?_
  rintro ⟨m,v,z',lo,last,after,point,streams,pending,status⟩
  exact .returned ⟨m,v,z',by omega,last,saved.join after,point,streams,pending,status⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
