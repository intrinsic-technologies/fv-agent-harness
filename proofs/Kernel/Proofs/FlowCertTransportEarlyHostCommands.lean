import Kernel.Proofs.FlowCertTransportEarlyCommand
import Kernel.Proofs.FlowCertTransportEarlyAttrReturn
import Kernel.Proofs.RunGuardHostCommands
import Kernel.Proofs.FlowCertTransportEarlyArmed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open RunGuardCold NicAdmin.Submit NicExec.AttrReturn
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a : PlatformState} {i j k l t u h n : Nat} {r : Regs}

theorem hostReplyKept (out : HostArmed w e sig b i x j z) (hb : Booted pin w e b) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) j z (HostReply w e sig b i x j z) := by
  obtain ⟨_,_,host,_,steps,first⟩ := out.first
  obtain ⟨_,_,_,entry,_,_⟩ := host.call.history
  have plan := pollKept first.signal hb.2.1 (.inl rfl) entry.rsi (by decide) entry.cx
    out.toHostPoll.timer.2.2.2 first.armed.polling (by decide)
  apply ((pollHistoryKept plan).map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ u => u.relabel (Assembly.Tick.nicRead u.logged.1))).weaken
  exact fun done => out.reply hb host steps (out.cut hb done.2) done.1

def AttrStartKept (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (l : Nat) (d : PlatformState) (t : Nat) (c : PlatformState) : Prop :=
  AttrCaller w e sig b x l d t c ∧
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 116 t c
      (fun k y => SecondPoll w e sig b 0x123fd58 0x123ff18 0x2099ce t c k y ∧
        InitialRing y ∧ y.nic.dev.ctrl.disabled = false)

theorem startAttributesKept (reply : HostReply w e sig b i x j z l d) (hb : Booted pin w e b)
    (ok : d.cpu.GPR[0].setWidth 32 ≠ 0) (req : AtRequest w e sig x.cpu.GPR l d t c) :
    AttrStartKept w e sig b x l d t c := by
  obtain ⟨_,_,watch⟩ := reply.cut.watch
  obtain ⟨idle,run,pending⟩ := reply.cut.accepted (reply.accepted ok)
  obtain ⟨cur,hist,pc,same,regs,events,_⟩ := req.early reply.host.ready idle watch.cursor
    watch.hist watch.before watch.regs watch.events
  have start : ReadyToSubmit 1 d := .early reply.host.ready.dma idle watch.regs watch.events
  have completion := (start.through req.path).2
  have marks : ClearFrom 1 c.cpu.external :=
    reply.cut.armed.later.frame (completion.mono fun _ => Or.inl)
  obtain ⟨_,_,origin⟩ := reply.cut.origin
  obtain ⟨_,_,_,_,_,first⟩ := origin.first
  have ring := firstRingThrough first origin.ring reply.cut.path
  have eventsAt := idleEvents idle reply.host.ready.dma ring watch.events
  have after := (eventsAt.throughQuiet (req.path.map fun _ _ _ _ _ step => step.1.1)).1
  have enabled : c.nic.dev.ctrl.disabled = false := by rw [same]; exact (hostBounds watch).2
  have plan := launchSecondRingKept hb.2.1 req.call (same.symm ▸ idle)
    (by rw [same]; exact run) (by rw [same]; exact pending) cur hist pc regs events marks
    after.state.ring enabled
  exact ⟨reply.next hb ok req,plan⟩

theorem attrRequestKept (reply : HostReply w e sig b i x j z l d) (hb : Booted pin w e b)
    (ok : d.cpu.GPR[0].setWidth 32 ≠ 0) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b)) 8 l d (AttrStartKept w e sig b x l d) :=
  ((hostSuccessKept (sig := sig) (i := l) reply.host hb.2.1 ok reply.tail).map
    (Q := Kept (Assembly.Tick w e sig b)) fun _ _ _ _ _ s => s.relabel (Assembly.Tick.nicGuarded s.logged.1)).weaken
    fun req => startAttributesKept reply hb ok req

theorem hostDownKept (reply : HostReply w e sig b i x j z l d) (hb : Booted pin w e b)
    (bad : d.cpu.GPR[0].setWidth 32 = 0) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b)) 13 l d (HostDown w e sig b x l d) := by
  apply ((hostRejectedKept (sig := sig) (i := l) reply.host hb.2.1 bad).map
    (Q := Kept (Assembly.Tick w e sig b)) fun _ _ _ _ _ s => s.relabel (Assembly.Tick.nicGuarded s.logged.1)).weaken
  intro t c exit
  obtain ⟨_,_,watch⟩ := reply.cut.watch
  obtain ⟨mac,cur,silent⟩ := exit.silent reply.recovering reply.host.ready.dma watch.cursor
  obtain ⟨prior,fr⟩ := reply.cut.prior.guarded (exit.path.map fun _ _ _ _ _ s => s.1)
  have path := exit.path.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩
  have fixed : Frame (AdminFixed w) d.cpu.external c.cpu.external :=
    exit.frame.mono fun _ hp => (hp.bounds hb.1).1.1
  exact ⟨reply.cut.toAdminPrefix.read hb path,reply.caller.read path exit.ready exit.fields fixed,
    exit,exit.bp.trans reply.bp,mac,cur,silent,prior,reply.cut.clear.frame fr⟩

theorem attrReplyKept (start : AttrStartKept w e sig b x l d t c) (hb : Booted pin w e b) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) t c (AttrReply w e sig b x l d) := by
  obtain ⟨h,launch⟩ := start
  apply ((pcHistory launch).plan.map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ s => s.relabel (Assembly.Tick.nicRead s.logged.1))).bind
  rintro k y ⟨steps,_,second,ring,enabled⟩
  have kept := second.signal.saved (.inl rfl) 0x123fe98
  have live := h.caller.read steps kept.ready kept.strings
    (kept.frame.mono fun _ hp => attrKept hb.1 (.inl hp))
  obtain ⟨_,_,_,_,_,_,_,pre,_⟩ := live.caller
  have plan := pollKept second.signal hb.2.1 (.inl rfl) h.request.si (by decide) h.request.cx
    pre.session.nonzero second.armed.polling (by decide)
  exact ((pollHistoryKept plan).map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ s => s.relabel (Assembly.Tick.nicRead s.logged.1))).weaken
    fun out => h.returned hb steps second ring enabled out.2 out.1

theorem hostCommandsKept (out : HostArmed w e sig b i x j z) (hb : Booted pin w e b) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) j z (fun t c =>
      ∃ l d, HostReply w e sig b i x j z l d ∧
        ((d.cpu.GPR[0].setWidth 32 = 0 ∧ HostDown w e sig b x l d t c) ∨
         (d.cpu.GPR[0].setWidth 32 ≠ 0 ∧ AttrReply w e sig b x l d t c))) := by
  apply (hostReplyKept out hb).bind
  intro l d reply
  by_cases bad : d.cpu.GPR[0].setWidth 32 = 0
  · exact (hostDownKept reply hb bad).plan.weaken fun done => ⟨l,d,reply,.inl ⟨bad,done⟩⟩
  · exact (attrRequestKept reply hb bad).plan.bind fun req =>
      (attrReplyKept req hb).weaken fun done => ⟨l,d,reply,.inr ⟨bad,done⟩⟩

end Kernel.Proofs.Direct.NetRun.Early
