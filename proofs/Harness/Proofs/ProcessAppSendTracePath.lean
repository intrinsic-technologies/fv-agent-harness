import Harness.Proofs.ProcessAppSendLow
import Harness.Proofs.ProcessAppSendInvoke
import Harness.Proofs.ProcessTransportAppReadRegularClockSpec
import Harness.Proofs.Guarantees.TlsJournalTraceSpec
import Harness.Proofs.ServiceStringPostHistory

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.PageTable Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.KernelSupport.LifterPaging (mapped_read)
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

structure TraceContext (r : KernelRun) (k t : Nat) : Prop where
  run : ServiceTrace.Run r k t
  key : Main.bootKey r k ≠ none
  step : RegularStep
  clock : AppRead.RegularClock
  calls : TlsTraceOnline

structure TraceSession (r : KernelRun) (k i t : Nat) (cfg : FilterConfig)
    (z : Socket) (peer : Peer) (s : Slot.CPU) : Prop where
  lo : k ≤ i
  hi : i ≤ t
  here : Boundary r i s
  reach : Reach cfg z
  online : z.phase = .online
  network : Recv.NetworkAt s cfg z peer
  setup : ActiveSetup r k i
  history : PostHistory r k i

variable {r : KernelRun} {k i j t n : Nat} {s u : Slot.CPU} {vs : List JobChannel.CoreTransfer.Word}
    {cfg : FilterConfig} {z : Socket} {peer : Peer}

theorem TraceContext.context (w : TraceContext r k t) : Context r k t :=
  ⟨w.run.pin,w.run.horizon,w.run.view,w.run.first,w.key,w.run.tls,w.run.forms⟩

theorem TraceContext.keep (w : TraceContext r k t) (h : TraceSession r k i t cfg z peer s)
    (le : i ≤ j) (jt : j ≤ t) (dest : Boundary r j u) (same : SameTransport s u)
    (low : CleanLow r i j) :
    TraceSession r k j t cfg z peer u := by
  have kj := Nat.le_trans h.lo le
  refine ⟨kj,jt,dest,h.reach,h.online,h.network.preserve h.reach same (.backed ?_),
    h.setup.advance le (NoReset.low low),h.history.low le low⟩
  have live := w.run.view.backed 0 j (by omega) (by omega) dest.user
  intro x valid
  have bytes := dest.agree.bytes x.toNat valid
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at bytes
  have addr : (Window.view Slot.home Slot.pages).vaToPa x = some (Slot.phys x) :=
    Window.translates.mpr ⟨valid,rfl⟩
  have mapped := (mapped_read u.external addr).symm.trans bytes
  have ok := live _ (userByteAddress_in_slot (dest.mapped _ valid))
  exact (congrArg Option.isSome mapped).trans ok

theorem StackWalk.through (path : StackWalk s u) (w : TraceContext r k t)
    (ki : k ≤ i) (it : i ≤ t) (here : Boundary r i s) (src : s.RIP.toNat < 0x100004c6e) (clear : s.RIP ≠ pcAt 0x90) :
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      Boundary r m u ∧ CleanLow r i m := by
  induction path generalizing i with
  | nil => exact .inr ⟨i,Nat.le_refl _,it,.empty,here,CleanLow.empty⟩
  | cons edge site write safe _ ih =>
    apply (stepLow w.run ki it here edge src clear (.stack write safe) site).bind
    rintro m le mt _ ⟨_,dest,first⟩
    apply (ih (Nat.le_trans ki le) mt dest site.2.2.2 site.1.2).bind
    rintro n _ nt _ ⟨last,tail⟩
    exact .inr ⟨n,Nat.le_refl _,nt,.empty,last,CleanLow.join first tail⟩

theorem TraceContext.travel (w : TraceContext r k t) (h : TraceSession r k i t cfg z peer s)
    (src : s.RIP.toNat < 0x100004c6e) (clear : s.RIP ≠ pcAt 0x90) (path : StackWalk s u) (same : SameTransport s u) :
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      TraceSession r k m t cfg z peer u := by
  apply (path.through w h.lo h.hi h.here src clear).bind
  rintro m le mt _ ⟨dest,low⟩
  exact .inr ⟨m,Nat.le_refl _,mt,.empty,w.keep h le mt dest same low⟩

theorem TraceContext.path (w : TraceContext r k t) (h : TraceSession r k i t cfg z peer s)
    (src : s.RIP.toNat < 0x100004c6e) (clear : s.RIP ≠ pcAt 0x90) (p : Path s u n) :
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      TraceSession r k m t cfg z peer u :=
  w.travel h src clear (.same p.unchanged) (sameMemory p.mem)

theorem TraceContext.sample (w : TraceContext r k t) (h : TraceSession r k i t cfg z peer s)
    (point : Secure.Point s 0x1728 6 vs) (dist : (stackPtr s).toNat + 64 = 0x103fef980) :
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      ∃ a b u value, TraceSession r k m t cfg z peer u ∧ Secure.Point u 0x172d 6 vs ∧
        Stable (environment r k t) s u ∧ Mixed (environment r k t) s u [.syscall a b] ∧
        Clock.Response a b value ∧ gpr u 0 = value.ns := by
  obtain ⟨v,call,edge⟩ := clockStep point
  apply (w.clock (d := 0) w.run h.lo h.hi h.here point.toFrame call edge
    (by unfold Launch.Machine.srcEnd; omega) (by decide) (by decide) (by decide)).bind
  rintro m le mt _ ⟨_,a,b,u,value,dest,path,system,resp,back,low⟩
  obtain ⟨after,same,stable,mix⟩ := clockBack (r := r) (k := k) (t := t) point path system back
  exact .inr ⟨m,Nat.le_refl _,mt,.empty,a,b,u,value,w.keep h le mt dest same low,
    after,stable,mix,resp,back.answer⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
