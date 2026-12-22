import Harness.Proofs.ProcessTransportConnectRetire

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z z' : Socket}
    {s u v root : Slot.CPU} {j : Nat} {pad : Word}

structure ClosePoint (root s : Slot.CPU) (pad : Word) (cfg : FilterConfig)
    (z : Socket) (j : Nat) : Prop where
  frame : Fr s j 36 (closeSaved root pad [])
  context : CloseContext root s
  active : CloseWait s cfg z

theorem Linked.closeTick (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (atS : ClosePoint root s pad cfg z 0xbd7) :
    WireFromTls r t ∨ ∃ m u, n < m ∧ NoSend r (k+n) (k+m) ∧
      ((Linked r k m t cfg z u ∧ ClosePoint root u pad cfg z 0xbea) ∨
       (∃ v, Linked r k m t cfg z v ∧ ClosePoint root u pad cfg z 0xbe1 ∧
         EnterPoll u v 0xbe6 0 (closeSaved root pad []) ∧ CloseWait v cfg z)) := by
  obtain ⟨x,a,call⟩ := readCloseClock (n := 30) atS.frame
  rcases h.readTime p run view dispatch atS.frame call with done|⟨l,b,y,value,lt,here,pre,back⟩
  · exact .inl done
  obtain ⟨u,path,frame,active,regs⟩ := (atS.active.clock call back).deadline back.frame
  have ctx := (atS.context.clock back).same path.mem regs
  rcases here.walkQuiet p run path.walk with done|⟨o,le,link,mid⟩
  · exact .inl done
  by_cases before : (gpr y 0).toNat < (gpr y 3).toNat
  · rw [ite_eq_left before] at frame
    obtain ⟨v,enter,w,_⟩ := active.poll (n := 0) frame
    rcases link.stepQuiet p run enter.cert with done|⟨m,hi,last,post⟩
    · exact .inl done
    exact .inr ⟨m,u,by omega,pre.join (mid.join post),
      .inr ⟨v,last,⟨frame,ctx,active⟩,enter,w⟩⟩
  · rw [ite_eq_right before] at frame
    exact .inr ⟨o,u,by omega,pre.join mid,.inl ⟨link,frame,ctx,active⟩⟩

theorem ClosePoint.afterPoll (atS : ClosePoint root s pad cfg z 0xbe1)
    (enter : EnterPoll s u 0xbe6 0 (closeSaved root pad []))
    (resp : Poll.Online u v 0xbe6 (closeSaved root pad []) cfg z z') :
    ∃ w, (CertPath v w 0xbea ∧ ClosePoint root w pad cfg z' 0xbea) ∨
      (CertPath v w 0xbd7 ∧ ClosePoint root w pad cfg z' 0xbd7) := by
  obtain ⟨frame,sp,saved,writes,active⟩ := enter.online atS.frame atS.context.room resp
  obtain ⟨x,px,fx,wx,gx⟩ := active.afterPoll frame
  have cx := (atS.context.callee sp saved writes).same px.mem gx
  cases zero : dword v 0 == 0 with
  | false =>
    rw [zero] at px fx
    exact ⟨x,.inl ⟨px,fx,cx,wx⟩⟩
  | true =>
    rw [zero] at px fx
    obtain ⟨w,pw,fw,keep⟩ := drainDecision fx wx.access wx.socket wx.phase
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

theorem Linked.closeAfterPoll (h : Linked r k n t cfg z' v) (p : Horizon r k t)
    (run : Simulates r k t) (atS : ClosePoint root s pad cfg z 0xbe1)
    (enter : EnterPoll s u 0xbe6 0 (closeSaved root pad []))
    (resp : Poll.Online u v 0xbe6 (closeSaved root pad []) cfg z z') :
    WireFromTls r t ∨ ∃ m w, n ≤ m ∧ Linked r k m t cfg z' w ∧
      NoSend r (k+n) (k+m) ∧
      (ClosePoint root w pad cfg z' 0xbea ∨ ClosePoint root w pad cfg z' 0xbd7) := by
  obtain ⟨w,⟨path,endAt⟩|⟨path,next⟩⟩ := atS.afterPoll enter resp
  · rcases h.walkQuiet p run path.walk with done|⟨m,le,last,q⟩
    · exact .inl done
    exact .inr ⟨m,w,le,last,q,.inl endAt⟩
  · rcases h.walkQuiet p run path.walk with done|⟨m,le,last,q⟩
    · exact .inl done
    exact .inr ⟨m,w,le,last,q,.inr next⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
