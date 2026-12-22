import Kernel.Proofs.RunGuardHostCaller
import Kernel.Proofs.NicAdminSubmitRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Registry NicAdmin.Submit NicExec.AttrReturn
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c : PlatformState} {i k j l t : Nat}

structure HostReply (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (j : Nat) (z : PlatformState) (l : Nat) (d : PlatformState) : Prop where
  cut : HostCut w e sig b j z l d
  caller : AdminCaller w e sig b l d
  host : HostReturn w e x.cpu.GPR d
  bp : x.cpu.GPR[5] = 0x123ffd0
  base : x.cpu.GPR[14] = 0xa8000040
  tail : memLoad d.cpu.external 0x62a9e0 16 = 1
  accepted : d.cpu.GPR[0].setWidth 32 ≠ 0 →
    NicAdmin.Accepted d.cpu.external (bump (NicAdmin.slot 0)) 0
  result : ∃ k y, PortCodec.AtHost w e sig b i x k y ∧
    Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k y l d ∧
    CallReturned w e 0x123fd58 0x123fe20 0x123fda0 0x2099ae 0 y d

theorem HostArmed.reply (out : HostArmed w e sig b i x j z) (hb : Booted pin w e b)
    (host : PortCodec.AtHost w e sig b i x k y)
    (steps : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k y j z)
    (cut : HostCut w e sig b j z l d)
    (ret : CallReturned w e 0x123fd58 0x123fe20 0x123fda0 0x2099ae 0 y d) :
    HostReply w e sig b i x j z l d := by
  obtain ⟨bp,_,_,start⟩ := out.start
  have full := steps.trans (cut.path.map fun _ _ _ _ _ s => ⟨s.1.pre.read,s.2⟩)
  have caller := (callerAtHost hb host).read full ret.ready ret.strings
    (ret.frame.mono fun _ hp => hostKept hb.1 (.inl hp))
  have back := NicExec.AttrReturn.resume start host.call ret.ready ret.pc ret.sp ret.keep
    (ret.frame.mono fun _ hp => hostKept hb.1 (.inr hp))
  exact ⟨cut,caller,back,bp,start.base,ret.tail,ret.accepted,k,y,host,full,ret⟩

theorem HostArmed.returnPlan (out : HostArmed w e sig b i x j z) (hb : Booted pin w e b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j z (HostReply w e sig b i x j z) := by
  obtain ⟨_,_,host,_,steps,first⟩ := out.first
  obtain ⟨_,_,_,entry,_,_⟩ := host.call.history
  have plan := first.signal.poll hb.2.1 (.inl rfl) entry.rsi (by decide) entry.cx
    out.toHostPoll.timer.2.2.2 first.armed.polling (by decide)
  exact (out.pollPlan hb plan).weaken fun done => out.reply hb host steps done.1 done.2

theorem HostReply.recovering (reply : HostReply w e sig b i x j z l d) :
    NicAdmin.Mac.Recovering d := by
  obtain ⟨_,_,watch⟩ := reply.cut.watch
  have small : d.nic.dev.adminHead < 2 := by
    rcases reply.cut.armed.polling.poll with ⟨head,_,_⟩ | ⟨_,ans⟩
    · rw [head]; decide
    · rw [ans.head]; decide
  exact .inr ⟨hostEarlyPoll watch,by omega,.inl small⟩

structure AttrCaller (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (l : Nat) (d : PlatformState) (t : Nat) (c : PlatformState) : Prop
    extends AdminPrefix w e sig b t c where
  caller : AdminCaller w e sig b t c
  request : AtRequest w e sig x.cpu.GPR l d t c
  prior : NicExec.BeforePost e sig b t c
  clear : RunService.ClearCq c.cpu.external
  command : c.nic.dev.ctrl.adminTail = none ∧ c.nic.dev.adminHead = 1
  launch : Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 116 t c
    (fun k y => SecondPoll w e sig b 0x123fd58 0x123ff18 0x2099ce t c k y ∧
      InitialRing y ∧ y.nic.dev.ctrl.disabled = false)

theorem HostReply.next (reply : HostReply w e sig b i x j z l d) (hb : Booted pin w e b)
    (ok : d.cpu.GPR[0].setWidth 32 ≠ 0) (req : AtRequest w e sig x.cpu.GPR l d t c) :
    AttrCaller w e sig b x l d t c := by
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
  have plan := launchSecondRing hb.2.1 req.call (same.symm ▸ idle)
    (by rw [same]; exact run) (by rw [same]; exact pending) cur hist pc regs events marks
    after.state.ring enabled
  have path := req.path.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩
  obtain ⟨prior,kept⟩ := reply.cut.prior.guarded (req.path.map fun _ _ _ _ _ s => s.1)
  have fixed : Frame (AdminFixed w) d.cpu.external c.cpu.external := by
    apply req.frame.mono
    intro p hp
    obtain ⟨prot,gap,_⟩ := hp.bounds hb.1
    refine ⟨prot.1,?_⟩
    unfold Window at gap ⊢
    omega
  exact ⟨reply.cut.toAdminPrefix.read hb path,
    reply.caller.read path req.call.ready req.strings fixed,req,prior,reply.cut.clear.frame kept,
    ⟨by rw [same]; exact idle.free,by rw [same]; exact pending.head⟩,plan⟩

theorem HostReply.requestPlan (reply : HostReply w e sig b i x j z l d) (hb : Booted pin w e b)
    (ok : d.cpu.GPR[0].setWidth 32 ≠ 0) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b) 8 l d (AttrCaller w e sig b x l d) :=
  ((reply.host.success (sig := sig) (i := l) hb.2.1 ok reply.tail).map
    (Q := Assembly.Tick w e sig b) fun _ _ _ _ _ s => Assembly.Tick.nicGuarded s.1).weaken
    fun req => reply.next hb ok req

end Kernel.Proofs.Direct.RunGuardCold
