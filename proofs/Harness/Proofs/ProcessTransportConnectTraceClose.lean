import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportConnectTraceDrain
import Harness.Proofs.ProcessTransportConnectTraceShutdown
import Harness.Proofs.ProcessTransportConnectTraceArrival
import Harness.Proofs.ProcessTransportConnectTraceRetry
import Harness.Proofs.ProcessTransportConnectSent

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2300000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (CertQuiet ServiceQuiet)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local instance] SiteScope.noFill
local notation "Fr" => Launch.Machine.Frame
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k t start i : Nat} {cfg : FilterConfig}
    {z : Socket} {s u root : Slot.CPU} {pad : Word}

def Shutdown (r : KernelRun) (k t start : Nat) (cfg : FilterConfig) (root : Slot.CPU) : Prop :=
  Cut r k t start ∨ ∃ m y v, Here r k t start m cfg y v ∧
    DirectBack root v 0x1878 ∧ SocketAt v y ∧ y.phase = .idle

def LowShutdown (r : KernelRun) (k t start : Nat) (cfg : FilterConfig) (root : Slot.CPU) : Prop :=
  LowCut r k t start ∨ ∃ m y v, Here r k t start m cfg y v ∧
    DirectBack root v 0x1878 ∧ SocketAt v y ∧ y.phase = .idle

theorem Here.retire (h : Here r k t start i cfg z s)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet) (path : ProtectedWalk s u)
    (out : RetiredSocket s u cfg z (pcAt 0x1878)) (back : DirectBack root u 0x1878) :
    LowShutdown r k t start cfg root := by
  rcases h.walk run walk path back.rip with done|⟨m,_,last⟩
  · exact .inl done
  exact .inr ⟨m,netClose z,u,last.model out.reach,back,out.atT,rfl⟩

theorem Here.closeFinish (h : Here r k t start i cfg z s)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet)
    (f : Fr s 0xc11 36 (closeSaved root pad [])) (ctx : CloseContext root s)
    (online : z.phase = .online) (access : GlobalAccess s)
    (tx : memLoad s.external Global.net_stats 64 = BitVec.ofNat 64 z.frames.length) :
    LowShutdown r k t start cfg root := by
  obtain ⟨u,out,path,sp,kept,writes⟩ := finish ctx f access tx online h.reach
  exact h.retire run walk path out ⟨out.ready,out.rip,sp,kept,writes⟩

theorem Here.publishFin (h : Here r k t start i cfg z s)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet) (tx : TraceSendSegment)
    (atS : ClosePoint root s pad cfg z 0xbea) : LowShutdown r k t start cfg root := by
  have w := atS.active
  obtain ⟨u,regs,⟨_,path,frame⟩|⟨_,path,frame⟩⟩ :=
    protectedFinishDecision atS.frame w.access w.socket w.phase h.reach
  · have ctx := atS.context.same path.mem regs
    have room := ctx.room
    have wu := w.same path.mem
    obtain ⟨peer,known⟩ := wu.peer
    obtain ⟨a,pre,call,access,socket,route,_,args,stamp,seg⟩ :=
      protectedEnterFin (n := 16) frame wu.access wu.reach wu.socket wu.route wu.phase
        known (by change globalEnd + 8 ≤ (stackPtr u).toNat; omega)
    rcases h.walk run walk (path.safe.join pre) call.frame.rip with done|⟨j,_,ask⟩
    · exact .inl done
    have depth := call.depth
    rcases ask.send run tx call.frame ⟨access,route,socket,ask.reach⟩ stamp args seg
        (by change globalEnd + 152 ≤ (stackPtr a).toNat; omega) with done|⟨l,b,ok,_,last,res⟩
    · exact .inl done
    obtain ⟨f,sp,kept,writes⟩ := call.restore frame room res.frame res.sp res.saved res.writes
    have after := res.control ask.reach socket wu.phase peer.rcvNxt peer.window true
    exact last.closeFinish run walk f (ctx.callee sp kept writes)
      (by cases ok; exact w.phase; rfl) res.access after.tx
  · have ctx := atS.context.same path.mem regs
    have wu := w.same path.mem
    rcases h.walk run walk path.safe frame.rip with done|⟨j,_,link⟩
    · exact .inl done
    exact link.closeFinish run walk frame ctx wu.phase wu.access wu.socket.tx

theorem Here.netCloseThroughLow (h : Here r k t start i cfg z s)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet)
    (tx : TraceSendSegment) (online : TracePollOnline) (frame : Fr s 0xba6 39 [pcAt 0x1878])
    (room : globalEnd+312 ≤ (stackPtr s).toNat) (wait : CloseWait s cfg z) :
    LowShutdown r k t start cfg s := by
  by_cases dead : memLoad s.external Global.state 32 = 4
  · obtain ⟨u,path,out,sp,keep⟩ := protectedDeadClose frame
      (Nat.lt_of_lt_of_le (by decide) frame.wide) wait.access wait.socket wait.phase h.reach dead
    have free : ∀ j ∈ preserved, j ∉ ([0,4] : List Reg) := by decide
    exact h.retire run walk (path rfl) out ⟨out.ready,out.rip,sp,
      fun j ok => keep j (free j ok),out.protect (by omega)⟩
  rcases h.drain run walk online frame room wait dead with done|⟨m,w,y,pad,link,pt⟩
  · exact .inl done
  exact link.publishFin run walk tx pt

theorem Here.netCloseThrough (h : Here r k t start i cfg z s)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet)
    (tx : TraceSendSegment) (online : TracePollOnline) (frame : Fr s 0xba6 39 [pcAt 0x1878])
    (room : globalEnd+312 ≤ (stackPtr s).toNat) (wait : CloseWait s cfg z) :
    Shutdown r k t start cfg s := by
  rcases h.netCloseThroughLow run walk tx online frame room wait with cut | done
  · exact .inl cut.1
  · exact .inr done

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
