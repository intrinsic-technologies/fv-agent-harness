import Kernel.Proofs.RunGuardHostReply
import Kernel.Proofs.RunGuardAdminCoverage
import Kernel.Proofs.DmaRunSafeEarly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions BootPair Registry NicAdmin.Submit NicExec.AttrReturn
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a : PlatformState} {i j k l t u : Nat}

structure HostDown (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (l : Nat) (d : PlatformState) (t : Nat) (c : PlatformState) : Prop
    extends AdminPrefix w e sig b t c where
  caller : AdminCaller w e sig b t c
  exit : Down w e sig x.cpu.GPR l d t c
  bp : c.cpu.GPR[5] = 0x123ffd0
  mac : NicAdmin.Mac.Recovering c
  cur : RunMac.Cursor w e sig b t c
  silent : Span e sig NicAdmin.Silent l d t c
  prior : NicExec.BeforePost e sig b t c
  clear : RunService.ClearCq c.cpu.external

theorem HostReply.down (reply : HostReply w e sig b i x j z l d) (hb : Booted pin w e b)
    (bad : d.cpu.GPR[0].setWidth 32 = 0) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b) 13 l d (HostDown w e sig b x l d) := by
  apply ((reply.host.rejected (sig := sig) (i := l) hb.2.1 bad).map
    (Q := Assembly.Tick w e sig b) fun _ _ _ _ _ s => Assembly.Tick.nicGuarded s.1).weaken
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

structure AttrReply (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (l : Nat) (d : PlatformState) (u : Nat) (a : PlatformState) : Prop
    extends AdminPrefix w e sig b u a where
  caller : AdminCaller w e sig b u a
  prior : NicExec.BeforePost e sig b u a
  clear : RunService.ClearCq a.cpu.external
  armed : Armed 1 a
  watch : AttributeWatch w e sig b u a
  ring : InitialRing a
  enabled : a.nic.dev.ctrl.disabled = false
  saved : NicAdmin.Attr.Saved x.cpu.GPR a.cpu.external
  commands : Span e sig (NicExec.CommandEdge e sig) l d u a
  replay : ∃ t c, AtRequest w e sig x.cpu.GPR l d t c ∧
    Span e sig (RunIngress.BootCheck e sig) t c u a
  result : ∃ t c, AtRequest w e sig x.cpu.GPR l d t c ∧
    Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) t c u a ∧
    CallReturned w e 0x123fd58 0x123ff18 0x123fe98 0x2099ce 1 c a

theorem AttrReply.produced (h : AttrReply w e sig b x l d u a) :
    a.nic.dev.ctrl.produced = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_trans h.ring.paid (Nat.le_of_eq h.watch.hist.early.credit))

theorem AttrCaller.returned (h : AttrCaller w e sig b x l d t c) (hb : Booted pin w e b)
    (steps : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) t c k y)
    (second : SecondPoll w e sig b 0x123fd58 0x123ff18 0x2099ce t c k y)
    (ring : InitialRing y) (enabled : y.nic.dev.ctrl.disabled = false)
    (path : Span e sig (PC.protect (PollEdge w e sig)) k y u a)
    (ret : CallReturned w e 0x123fd58 0x123ff18 0x123fe98 0x2099ce 1 c a) :
    AttrReply w e sig b x l d u a := by
  have armed := (second.through path).1
  obtain ⟨watch,after,active⟩ := secondRingThrough second ring enabled path
  obtain ⟨start,initial⟩ := second.signal.beforePost (by decide) h.prior
  obtain ⟨prior,fr⟩ := start.preserved path fun dma chk => pollPreserves dma chk.1
  have full := steps.trans (path.map fun _ _ _ _ _ s => ⟨s.1.pre.read,s.2⟩)
  have caller := h.caller.read full ret.ready ret.strings
    (ret.frame.mono fun _ hp => attrKept hb.1 (.inl hp))
  have saved := h.request.saved.frame (ret.frame.mono fun _ hp => attrKept hb.1 (.inr hp))
  have req := h.request.path.map (Q := NicExec.CommandEdge e sig)
    fun _ _ _ _ _ q => q.1.1.commandEdge
  have poll := path.map (Q := NicExec.CommandEdge e sig) fun _ _ _ _ _ q => q.1.pre.commandEdge
  have issued := second.signal.cover h.prior h.command.1 h.command.2 (by decide)
    (DmaRun.SafeCommand.early 1)
  have waiting := start.noBuffers.coverPoll second.armed.polling.ready
    (pollSpan (w := w) start.dma (path.map fun _ _ _ _ _ q => q.1))
  exact ⟨h.toAdminPrefix.read hb full,caller,prior,(h.clear.frame initial).frame fr,
    armed,watch,after,active,saved,(req.trans second.signal.commands).trans poll,
    ⟨t,c,h.request,issued.trans waiting⟩,t,c,h.request,full,ret⟩

theorem AttrCaller.returnPlan (h : AttrCaller w e sig b x l d t c) (hb : Booted pin w e b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) t c (AttrReply w e sig b x l d) := by
  apply (h.launch.history.plan.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ s => Assembly.Tick.nicRead s.1)).bind
  rintro k y ⟨steps,_,second,ring,enabled⟩
  have kept := second.signal.saved (.inl rfl) 0x123fe98
  have live := h.caller.read steps kept.ready kept.strings
    (kept.frame.mono fun _ hp => attrKept hb.1 (.inl hp))
  obtain ⟨_,_,_,_,_,_,_,pre,_⟩ := live.caller
  have plan := second.signal.poll hb.2.1 (.inl rfl) h.request.si (by decide) h.request.cx
    pre.session.nonzero second.armed.polling (by decide)
  have logged := planPairedWith (w := w)
    (H := Span e sig (PC.protect (PollEdge w e sig)) k y) plan (.zero _ _)
    (fun edge step path => ⟨step.1.pre.read.modelReplay,path.snoc edge step⟩)
  exact (logged.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ s => Assembly.Tick.nicRead s.1.1.pre.read)).weaken
    fun out => h.returned hb steps second ring enabled out.2 out.1

theorem HostArmed.commands (out : HostArmed w e sig b i x j z) (hb : Booted pin w e b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j z (fun t c =>
      ∃ l d, HostReply w e sig b i x j z l d ∧
        ((d.cpu.GPR[0].setWidth 32 = 0 ∧ HostDown w e sig b x l d t c) ∨
         (d.cpu.GPR[0].setWidth 32 ≠ 0 ∧ AttrReply w e sig b x l d t c))) := by
  apply (out.returnPlan hb).bind
  intro l d reply
  by_cases bad : d.cpu.GPR[0].setWidth 32 = 0
  · exact (reply.down hb bad).plan.weaken fun done => ⟨l,d,reply,.inl ⟨bad,done⟩⟩
  · exact (reply.requestPlan hb bad).plan.bind fun req =>
      (req.returnPlan hb).weaken fun done => ⟨l,d,reply,.inr ⟨bad,done⟩⟩

end Kernel.Proofs.Direct.RunGuardCold
