import Kernel.Proofs.NicBarLinkReport
import Kernel.Proofs.DmaRunBootPublish
import Kernel.Proofs.NicBarLinkPublish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkRoute
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {start d h i j : Nat} {up : Bool} {r : Regs}

theorem published (hb : Booted pin w e b) (rx : RunService.BootRx e sig b i x)
    (idle : DmaRun.BootIdle x.nic.dev) (regs : AdminRegs x.nic.cfg x.cpu.external)
    (marks : DmaRun.Markers x.cpu.external) (online : LinkDrain.Online w e sig b i x j y) :
    DmaRun.ReadyBoot e sig b j y := by
  have safe := rx.active.acqChecks online.path fun hit =>
    let dma := DmaRun.flag_dma hit.1
    let quiet := hit.1.tracked.quiet.2.2
    ⟨dma.acq quiet,dma.preserves quiet (DmaRun.SetupStep.flag hit.1).2⟩
  refine ⟨online.init,rx.words.frame ?_,
    marks.frame (RunService.AcqSafe.through rx.active.scheduled.dma idle.admin safe).2,
    DmaRun.registered_flag regs online.out⟩
  refine ((NicExec.flagKeep _ _).mono ?_).trans
    (online.out.stable.mono fun _ hp => Inputs.stable hb.1 (RunService.counter_input hp))
  intro p hp
  unfold RunService.CounterBytes Window at hp
  unfold Window
  omega

theorem finish (hb : Booted pin w e b) (pre : LinkDrain.Begin w e sig b start d h up i x)
    (tx : EgressRun.BeforeTx e sig b i x) (queues : LinkDrain.Queues x)
    (mac : EgressRun.Adopted w e sig b i) (zero : FlagZero (traceWith e sig b) i)
    (sp : x.cpu.GPR[4] = 0x123fe90) (saved : NicExec.Saved r x.cpu.external)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11)
    (nz : NanoTime.mhz x.cpu.external ≠ 0)
    (regs : AdminRegs x.nic.cfg x.cpu.external) (marks : DmaRun.Markers x.cpu.external) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) i x (End w e sig b r i x) := by
  apply (LinkPoll.ticks b (LinkDrain.plan hb.2.1 pre)).bind
  rintro k z ⟨out,path⟩
  obtain ⟨hist,off⟩ := out.history hb tx mac zero path
  have seg := Segment.pass out.toPass path
  have stk := (out.keep 4 (by decide) (by decide)).trans sp
  have tail : (memLoad z.cpu.external 0x62a9e0 16).toNat ≤ 11 := by rw [out.tail]; exact bound
  have rx := out.rx pre.rx
  rcases out.result with failure | ⟨ok,_⟩
  · apply (offline hb out.ready rx hist.tx off failure stk
      (by rw [out.frequency]; exact nz) (out.caller saved) tail).weaken
    exact fun done => End.prepend seg done
  obtain ⟨q,t,l,sample⟩ := out.sample hb pre.rx tx queues ok
  apply (sample.publish hb out.ready.toReady ok hist.mac off).plan.bind
  intro n a online
  obtain ⟨sp',saved',bound'⟩ := online.caller stk (out.caller saved) tail
  have live := published hb rx (keepIdle pre.settled.state.idle out.same) (out.admin regs)
    (marks.frame (LinkDisable.acq out.mem)) online
  have pub : Segment w e sig k z n a :=
    ⟨online.path.map (fun _ _ _ _ _ hit => ⟨.inr hit.1,hit.2⟩),online.fields,
      DmaRun.publish_frame online.out⟩
  apply (onlineJump hb live online.status online.out.ready online.out.rip sp' saved' bound').plan.weaken
  exact fun done => End.prepend (seg.trans pub) done

end Kernel.Proofs.Direct.NicBar.LinkRoute
