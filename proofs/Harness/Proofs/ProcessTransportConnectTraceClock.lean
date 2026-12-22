import Harness.Proofs.ProcessServiceCallsClockProof
import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportConnectTrace
import Harness.Proofs.HighMainBootProtectReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (CertQuiet)
open ServiceElf.Ops Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local instance] SiteScope.noFill
local notation "Fr" => Launch.Machine.Frame
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k t start i j n : Nat} {s x a : Slot.CPU}
    {vs : List Word} {cfg : FilterConfig} {z : Socket}

theorem startConnectClockProtected (p : Fr s 0x352 (n+6) vs)
    (high : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat) :
    ∃ t a, CertClockCall (zone := SiteScope.all) s t a 0x357 ∧ ProtectedWalk s a := by
  have h : At s 0x352 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,call⟩ := h.call p.bank.room 0x164 0x357 0xfffffe0d (pinned352 p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep h (op352 p.wide) ⟨h.ip,p.bank.room⟩
    (pinned352 p.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨a,used,path⟩ := HighMain.BootTime.callProtected (zone := SiteScope.noFill) p call cert high
  exact ⟨t,a,CertClockCall.mk (zone := SiteScope.all) used.toClockCall
    (CleanProtectedWalk.forgetWalk used.cert),path⟩

theorem readConnectClockProtected (p : Fr s 0x36c (n+6) vs)
    (high : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat) :
    ∃ t a, CertClockCall (zone := SiteScope.all) s t a 0x371 ∧ ProtectedWalk s a := by
  have h : At s 0x36c := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,call⟩ := h.call p.bank.room 0x164 0x371 0xfffffdf3 (pinned36c p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep h (op36c p.wide) ⟨h.ip,p.bank.room⟩
    (pinned36c p.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨a,used,path⟩ := HighMain.BootTime.callProtected (zone := SiteScope.noFill) p call cert high
  exact ⟨t,a,CertClockCall.mk (zone := SiteScope.all) used.toClockCall
    (CleanProtectedWalk.forgetWalk used.cert),path⟩

theorem startCloseClockProtected (p : Fr s 0xbba (n+6) vs)
    (high : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat) :
    ∃ t a, CertClockCall (zone := SiteScope.all) s t a 0xbbf ∧ ProtectedWalk s a := by
  have h : At s 0xbba := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,call⟩ := h.call p.bank.room 0x164 0xbbf 0xfffff5a5 (pinnedbba p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep h (opbba p.wide) ⟨h.ip,p.bank.room⟩
    (pinnedbba p.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨a,used,path⟩ := HighMain.BootTime.callProtected (zone := SiteScope.noFill) p call cert high
  exact ⟨t,a,CertClockCall.mk (zone := SiteScope.all) used.toClockCall
    (CleanProtectedWalk.forgetWalk used.cert),path⟩

theorem readCloseClockProtected (p : Fr s 0xbd7 (n+6) vs)
    (high : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat) :
    ∃ t a, CertClockCall (zone := SiteScope.all) s t a 0xbdc ∧ ProtectedWalk s a := by
  have h : At s 0xbd7 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,call⟩ := h.call p.bank.room 0x164 0xbdc 0xfffff588 (pinnedbd7 p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep h (opbd7 p.wide) ⟨h.ip,p.bank.room⟩
    (pinnedbd7 p.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨a,used,path⟩ := HighMain.BootTime.callProtected (zone := SiteScope.noFill) p call cert high
  exact ⟨t,a,CertClockCall.mk (zone := SiteScope.all) used.toClockCall
    (CleanProtectedWalk.forgetWalk used.cert),path⟩

theorem Here.readTime {off : Nat} (h : Here r k t start i cfg z s)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet)
    (frame : Fr s off n vs) (call : CertClockCall (zone := SiteScope.all) s x a j) (pre : ProtectedWalk s a)
    (high : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat)
    (limit : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide) (dst : ProtectedOffset j := by decide)
    (low : j < 0x4c6e := by decide) :
    LowCut r k t start ∨ ∃ l b u v, i < l ∧ Here r k t start l cfg z u ∧
      CertClockBack (zone := SiteScope.all) (physicalEnv r k t) s a b u j n vs v := by
  have request := CertClockCall.toClockCall (zone := SiteScope.all) call
  rcases h.walk run walk pre request.request.pos.ip with done | ⟨m,le,asked⟩
  · exact .inl done
  rcases helperUntilReturn (ServiceTrace.helperClockSite (zone := SiteScope.all)
      run call high asked.lo asked.bound asked.toBoundary) with
    done | ⟨o,mo,ot,tail,lt,b,v,ret,edge,resp,site⟩
  · exact .inl (asked.stopLow done)
  have clean : CleanLow r m o := by
    intro p l q user
    rw [site p l q user]
    decide
  have reply := asked.next mo ot tail ret h.reach clean
  have scopedCall : CertClockCall (zone := SiteScope.noFill) s x a j :=
    ⟨request,pre.walk⟩
  obtain ⟨u,back,path⟩ := HighMain.BootTime.backProtected (zone := SiteScope.noFill)
    (env := physicalEnv r k t)
    scopedCall frame edge resp limit safe dst
  rcases reply.walk run walk path back.frame.rip low with done | ⟨l,ol,last⟩
  · exact .inl done
  exact .inr ⟨l,b,u,v,by omega,last,CertClockBack.mk (zone := SiteScope.all)
    back.toClockBack (CleanProtectedWalk.forgetWalk back.cert)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
