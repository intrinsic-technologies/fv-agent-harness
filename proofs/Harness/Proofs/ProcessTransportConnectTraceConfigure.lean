import Harness.Proofs.ProcessTransportConnectTraceRound
import Harness.Proofs.ProcessTransportConnectTraceOpen
import Harness.Proofs.ProcessTransportConnectTraceArrival
import Harness.Proofs.ProcessTransportConnectResults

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
open _root_.Harness.Proofs.ProcessScrub (CertQuiet)
open JobChannel.Network.Fixture ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local instance] SiteScope.noFill
local notation "Fr" => Launch.Machine.Frame
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k t start i : Nat} {cfg : FilterConfig}
    {z : Socket} {s root : Slot.CPU} {pad : Word} {prior : Seed}

theorem Here.deadline (h : Here r k t start i cfg z s)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet)
    (f : Fr s 0x352 36 (connectSaved root pad [])) (ctx : ConnectContext root s)
    (depth : (stackPtr s).toNat+40 = (stackPtr root).toNat)
    (room : globalEnd+328 ≤ (stackPtr root).toNat) (wait : ConnectWait s cfg z) :
    LowCut r k t start ∨ ∃ m u, Here r k t start m cfg z u ∧ ConnectPoint root u pad cfg z 0x36c := by
  have high : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat := by
    change globalEnd + 48 ≤ (stackPtr s).toNat
    omega
  obtain ⟨x,a,call,pre⟩ := startConnectClockProtected (n := 30) f high
  rcases h.readTime run walk f call pre high with done|⟨l,b,v,value,_,link,back⟩
  · exact .inl done
  obtain ⟨after,dist⟩ := ctx.clock depth room back
  obtain ⟨u,path,frame,next,_,_,sp,keep⟩ := openingTimer (wait.clock call back) back.frame
  rcases link.walk run walk path.safe frame.rip with done|⟨m,_,last⟩
  · exact .inl done
  exact .inr ⟨m,u,last,frame,after.same path.mem sp (keep 12 (by decide)) (keep 13 (by decide)),
    by rw [sp,dist],room,next⟩

theorem Here.netConnectThroughLow (h : Here r k t start i cfg (netConnect z prior) s)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet) (dispatch : ServiceTrace.Dispatch)
    (tx : TraceSendSegment) (opening : TracePollOpening)
    (f : Fr s 0x2a3 41 [pcAt 0x1568]) (room : globalEnd+328 ≤ (stackPtr s).toNat)
    (idle : z.phase = .idle) (data : ConnectionData s cfg z) :
    LowCut r k t start ∨ ∃ m u y seed, Here r k t start m cfg y u ∧
      ConnectBack s u cfg y ∧ Poll.Preserved (netConnect z seed) y := by
  have high : Launch.Machine.srcEnd + 40 ≤ (stackPtr s).toNat := by
    change globalEnd + 40 ≤ (stackPtr s).toNat
    omega
  obtain ⟨a,req,pre⟩ := randomRequestProtected (n := 36) f high
  rcases h.walk run walk pre req.frame.rip with done|⟨o,_,asked⟩
  · exact .inl done
  rcases asked.random dispatch run req high with done|⟨l,b,v,_,reply,rnd,post⟩
  · exact .inl done
  by_cases full : gpr b 0 = 6
  · obtain ⟨u,seed,pad,path,init,wait,_,frame,_,_,_⟩ :=
      openingFrom rnd post full data.access data.route data.socket idle data.reach
    obtain ⟨ctx,depth⟩ := ConnectContext.initial rnd init room
    rcases reply.walk run walk path frame.rip with done|⟨j,_,last⟩
    · exact .inl done
    rcases (last.model wait.reach).deadline run walk frame ctx depth room wait with
      done|⟨n,x,link,point⟩
    · exact .inl done
    rcases link.pollingLoop
        (go := fun u y => ConnectPoint s u pad cfg y 0x36c)
        (stop := fun u y => ConnectBack s u cfg y) point
        (fun next atU => next.openingRound run walk tx opening atU) with
      done|⟨m,w,y,_,out,same,exit⟩
    · exact .inl done
    exact .inr ⟨m,w,y,seed,out,exit,same⟩
  · obtain ⟨u,path,ready,ip,sp,kp,fail,_,_,writes,_⟩ :=
      reject rnd post full data.access idle data.reach
    rcases reply.walk run walk path ip with done|⟨m,_,last⟩
    · exact .inl done
    exact .inr ⟨m,u,netConnect z prior,prior,last,
      ⟨⟨ready,ip,sp,kp,writes (by omega)⟩,by simp [netConnect],.inl fail⟩,.refl _⟩

theorem Here.netConnectThrough (h : Here r k t start i cfg (netConnect z prior) s)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet) (dispatch : ServiceTrace.Dispatch)
    (tx : TraceSendSegment) (opening : TracePollOpening)
    (f : Fr s 0x2a3 41 [pcAt 0x1568]) (room : globalEnd+328 ≤ (stackPtr s).toNat)
    (idle : z.phase = .idle) (data : ConnectionData s cfg z) :
    Cut r k t start ∨ ∃ m u y seed, Here r k t start m cfg y u ∧
      ConnectBack s u cfg y ∧ Poll.Preserved (netConnect z seed) y := by
  rcases h.netConnectThroughLow run walk dispatch tx opening f room idle data with cut | done
  · exact .inl cut.1
  · exact .inr done

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open ConnectTrace
open _root_.Harness.Proofs.ProcessScrub (CertQuiet ServiceQuiet)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem configureThrough (go : ServiceQuiet) (walk : CertQuiet)
    (dispatch : ServiceTrace.Dispatch)
    (tx : TraceSendSegment) (opening : TracePollOpening) : ConfigureThrough := by
  intro r k i t z s run lo hi b reach point src sock idle sp
  have h := Here.beginAt lo hi b reach
  rcases h.enterConnect run go walk point src sock idle sp with
    done|⟨l,v,c,u,_,link,saved,entry⟩
  · exact .inl done
  rcases link.netConnectThrough (prior := z.seed) run walk dispatch tx opening
      entry.stack.frame entry.stack.high idle entry.data with
    done|⟨m,w,y,seed,out,res,same⟩
  · exact .inl done
  obtain ⟨after,state⟩ := entry.resume res.back
  obtain ⟨streams,pending⟩ := same.openStreams idle res.active
  have keep := saved.join after
  exact .inr ⟨m,out.since,out.bound,out.prior,y,w,out.toBoundary,out.reach,keep,state,
    keep.sp.trans sp,streams,pending,res.status,NoReset.low out.clean,out.clean⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
