import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportConnectTraceClock
import Harness.Proofs.ProcessTransportConnectTraceChoices
import Harness.Proofs.ProcessTransportConnectTracePoll
import Harness.Proofs.ProcessTransportConnectDrainLoop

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
attribute [local instance] SiteScope.noFill
local notation "Fr" => Launch.Machine.Frame
open Kernel.Spec.Guarantees Secure
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ProcessScrub (CertQuiet ServiceQuiet)
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k t start i : Nat} {cfg : FilterConfig} {z z' : Socket}
    {s u v root : Slot.CPU} {pad : Word} {vs : List Word}

theorem beginDrain (h : CloseWait root cfg z)
    (p : Fr root 0xba6 39 vs) (high : globalEnd+312 ≤ (stackPtr root).toNat)
    (live : memLoad root.external Global.state 32 ≠ 4) :
    ∃ t pad, ProtectedWalk root t ∧ CloseWait t cfg z ∧ CloseContext root t ∧
      Fr t 0xbba 36 (pad :: gpr root 3 :: gpr root 5 :: vs) := by
  obtain ⟨t,pad,path,wait,frame,depth,d,k⟩ := closingStart (n := 36) h p live
    (by change globalEnd + 24 ≤ (stackPtr root).toNat; omega)
  refine ⟨t,pad,path,wait,⟨depth,by omega,?_,.stack d (by omega) (Nat.le_refl _)⟩,frame⟩
  intro j mem ne3 ne5
  have free : ∀ r ∈ preserved, r ≠ 5 → r ∉ ([0,4,5] : List Reg) := by decide
  exact k j (free j mem ne5)

theorem afterDrainPoll (atS : ClosePoint root s pad cfg z 0xbe1)
    (enter : EnterPoll s u 0xbe6 0 (closeSaved root pad []))
    (resp : Poll.Online u v 0xbe6 (closeSaved root pad []) cfg z z') :
    ∃ w, (ProtectedPath v w 0xbea ∧ ClosePoint root w pad cfg z' 0xbea) ∨
      (ProtectedPath v w 0xbd7 ∧ ClosePoint root w pad cfg z' 0xbd7) := by
  obtain ⟨frame,sp,saved,writes,active⟩ := enter.online atS.frame atS.context.room resp
  obtain ⟨x,px,fx,wx,gx⟩ := closingAfter active frame
  have cx := (atS.context.callee sp saved writes).same px.mem gx
  cases zero : dword v 0 == 0 with
  | false =>
    rw [zero] at px fx
    exact ⟨x,.inl ⟨px,fx,cx,wx⟩⟩
  | true =>
    rw [zero] at px fx
    obtain ⟨w,pw,fw,keep⟩ := protectedDrainDecision fx wx.access wx.socket wx.phase
    have ctx := cx.localPath pw.mem (by
      intro j free
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
      exact keep j (by simpa only [List.mem_singleton] using free.1))
    have ww := wx.same pw.mem
    cases dr : z'.q.una.toBitVec == z'.q.nxt.toBitVec with
    | true =>
      rw [dr] at pw fw
      exact ⟨w,.inl ⟨px.join pw,fw,ctx,ww⟩⟩
    | false =>
      rw [dr] at pw fw
      exact ⟨w,.inr ⟨px.join pw,fw,ctx,ww⟩⟩

theorem Here.drainRound (h : Here r k t start i cfg z s)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet)
    (online : TracePollOnline) (atS : ClosePoint root s pad cfg z 0xbd7) :
    LowCut r k t start ∨ ∃ m w y, i < m ∧ Here r k t start m cfg y w ∧ Poll.Preserved z y ∧
      (ClosePoint root w pad cfg y 0xbea ∨ ClosePoint root w pad cfg y 0xbd7) := by
  have high : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat := by
    change globalEnd + 48 ≤ (stackPtr s).toNat
    have := atS.context.room
    omega
  obtain ⟨x,a,call,first⟩ := readCloseClockProtected (n := 30) atS.frame high
  rcases h.readTime run walk atS.frame call first high with done|⟨l,b,y,value,lt,here,back⟩
  · exact .inl done
  obtain ⟨p,path,frame,active,regs⟩ := closingDeadline (atS.active.clock call back) back.frame
  have ctx := (atS.context.clock back).same path.mem regs
  rcases here.walk run walk path.safe frame.rip (by split <;> decide) with done|⟨o,le,link⟩
  · exact .inl done
  by_cases before : (gpr y 0).toNat < (gpr y 3).toNat
  · rw [ite_eq_left before] at frame
    rcases link.pollOnline run walk online frame ctx.room active with
      done|⟨j,u,v,z',ord,reply,enter,resp⟩
    · exact .inl done
    obtain ⟨w,⟨tail,last⟩|⟨tail,next⟩⟩ :=
      afterDrainPoll (root := root) (pad := pad) ⟨frame,ctx,active⟩ enter resp
    · rcases reply.walk run walk tail.safe tail.ip with done|⟨m,hi,out⟩
      · exact .inl done
      exact .inr ⟨m,w,z',by omega,out,resp.same,.inl last⟩
    · rcases reply.walk run walk tail.safe tail.ip with done|⟨m,hi,out⟩
      · exact .inl done
      exact .inr ⟨m,w,z',by omega,out,resp.same,.inr next⟩
  · rw [ite_eq_right before] at frame
    exact .inr ⟨o,p,z,by omega,link,.refl z,.inl ⟨frame,ctx,active⟩⟩

theorem Here.drain (h : Here r k t start i cfg z s)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet)
    (online : TracePollOnline) (frame : Fr s 0xba6 39 [pcAt 0x1878])
    (room : globalEnd+312 ≤ (stackPtr s).toNat) (wait : CloseWait s cfg z)
    (live : memLoad s.external Global.state 32 ≠ 4) :
    LowCut r k t start ∨ ∃ m w y pad, Here r k t start m cfg y w ∧ ClosePoint s w pad cfg y 0xbea := by
  obtain ⟨v,pad,path,active,ctx,f⟩ := beginDrain wait frame room live
  rcases h.walk run walk path f.rip with done|⟨o,le,link⟩
  · exact .inl done
  have high : Launch.Machine.srcEnd + 48 ≤ (stackPtr v).toNat := by
    change globalEnd + 48 ≤ (stackPtr v).toNat
    have := ctx.room
    omega
  obtain ⟨x,a,call,pre⟩ := startCloseClockProtected (n := 30) f high
  rcases link.readTime run walk f call pre high with done|⟨l,b,y,value,lt,here,back⟩
  · exact .inl done
  obtain ⟨u,pu,fu,wu,_,keep⟩ := closingTimer (active.clock call back) back.frame
  rcases here.walk run walk pu.safe fu.rip (by split <;> decide) with done|⟨j,hi,atU⟩
  · exact .inl done
  have ctx' := (ctx.clock back).localPath pu.mem keep
  cases drained : z.q.una.toBitVec == z.q.nxt.toBitVec with
  | true =>
    rw [drained] at fu
    exact .inr ⟨j,u,z,pad,atU,fu,ctx',wu⟩
  | false =>
    rw [drained] at fu
    rcases atU.pollingLoop
        (go := fun a z' => ClosePoint s a pad cfg z' 0xbd7)
        (stop := fun a z' => ClosePoint s a pad cfg z' 0xbea)
        ⟨fu,ctx',wu⟩ (fun next pt => next.drainRound run walk online pt)
        with done|⟨m,w,z',_,out,_,endAt⟩
    · exact .inl done
    exact .inr ⟨m,w,z',pad,out,endAt⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
