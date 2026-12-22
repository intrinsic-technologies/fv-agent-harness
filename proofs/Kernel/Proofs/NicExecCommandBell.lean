import Kernel.Proofs.NicExecCommandTick
import Kernel.Proofs.NicExecCommandIdle
import Kernel.Proofs.DmaRunPollReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open NicAdmin FlowCert NicBar
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m n : Ram} {s a t : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}
  {e : PlatformEnv} {sig : SignalSchedule} {x y : PlatformState} {o : StepObs} {h k : Nat}

open Submit
variable {w : InitialWorld} {b : PlatformState} {i j : Nat}

theorem fire (f : Fired w e sig h (request h) i b k x y o)
    (pre : Between h x.nic.dev) (state : EventState 0 false x)
    (lo : 2 ≤ h) (hi : h < 10)
    (credit : h = 4 → x.nic.dev.ctrl.credits = 16)
    (regs : AdminRegs x.nic.cfg (sentRam x h)) (zero : h = 9 → RssZero (sentRam x h)) :
    Tracking h y.nic.dev y.cpu.external ∧ EventRing y.nic.dev y.cpu.external 0 false ∧
      y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits ∧ EventTrace x y o := by
  exact pre.door state lo hi credit f.issued.edge f.retired f.event
    (control_store x.cpu.external (BitVec.ofNat 32 (h+1)) (off := Reg.aqDb)
      (by unfold OtherWord; decide)) regs f.wireBytes zero

theorem sent (out : Sent w e sig h (request h) i b j y) (pre : Between h b.nic.dev)
    (state : EventState 0 false b) (lo : 2 ≤ h) (hi : h < 10)
    (credit : h = 4 → b.nic.dev.ctrl.credits = 16)
    (regs : AdminRegs b.nic.cfg b.cpu.external) (aenq : AenqRegs b.nic.cfg b.cpu.external)
    (zero : h = 9 → RssZero b.cpu.external) (marks : ClearFrom h b.cpu.external) :
    Watching h y ∧ Armed h y ∧ y.nic.dev.ctrl.credits = b.nic.dev.ctrl.credits ∧
      Span e sig (fun _ => EventTrace) i b j y := by
  have capture : ∀ {l u z obs}, Fired w e sig h (request h) i b l u z obs →
      DmaRun.PollReady u.nic.cfg (DmaRun.captureStep u.nic.cfg u.nic.dev (sentRam u h)).nic
        (DmaRun.captureStep u.nic.cfg u.nic.dev (sentRam u h)).ram := by
    intro l u z obs f
    have old := pre.through state.dma f.pauses fun g => g.1.tracked.quiet.2.2
    obtain ⟨_,pay⟩ := state.throughQuiet (w := w) (f.pauses.map fun _ _ _ _ _ g => g.1)
    obtain ⟨ar,ae⟩ := f.registers regs aenq
    let a := beginStep u.nic.cfg u.nic.dev (sentRam u h)
    let t := DmaRun.captureStep u.nic.cfg u.nic.dev (sentRam u h)
    let v := (h+1).toUInt32
    have bar := (DmaRun.poll_result f.issued.edge f.retired).1.trans f.event
    have captured : t = handle a ⟨Reg.aqDb,v⟩ := by
      unfold t DmaRun.captureStep
      rw [bar]
      rfl
    have inputs : Frame AdminInput (sentRam u h) t.ram := by
      refine (DmaRun.capture_writes u.nic.cfg u.nic.dev (sentRam u h)).frame ?_
      intro p hit hp
      unfold DmaRun.BarStore at hit
      unfold AdminInput Window at hp
      omega
    obtain ⟨eq,admin⟩ := adminHandle a v old.layout.live old.idle ar old.layout.openAQ
    have dev : t.nic = armAdmin u.nic.dev (h+1) := by
      rw [captured]
      have val : v.toNat = h+1 := Nat.mod_eq_of_lt (by omega : h+1 < 4294967296)
      exact eq.trans (congrArg (armAdmin u.nic.dev) val)
    have frame : Frame ControlMem (sentRam u h) t.ram := by
      rw [captured]
      exact (handleDoor a v old.layout.live old.idle).1
    have track : Tracking h t.nic t.ram := by rw [dev]; exact old.armed t.ram
    change DmaRun.PollReady u.nic.cfg t.nic t.ram
    refine .boot (DmaRun.BootPoll.ofTracking track lo hi (by rw [captured]; exact admin)
      (ae.keep (frame.mono fun _ hp => .inl hp)) ?_
      (f.wireBytes.frame (by omega) (inputs.mono fun _ hp => .inl hp))
      (fun e9 => rssKeep (zero e9) (f.inputs.trans inputs)))
    intro e4
    rw [dev]
    exact pay.trans (credit e4)
  have arm := out.armed (by omega) pre.head pre.clean pre.idle regs marks
    (.boot (DmaRun.BootPoll.ofBetween pre regs aenq)) capture
  obtain ⟨l,u,obs,rfl,f⟩ := out.last
  have old := pre.through state.dma f.pauses fun g => g.1.tracked.quiet.2.2
  obtain ⟨before,pay⟩ := state.throughQuiet (w := w) (f.pauses.map fun _ _ _ _ _ g => g.1)
  obtain ⟨post,ring,paid,ev⟩ := fire f old before.state lo hi (fun eq => pay.trans (credit eq))
    (f.registers regs aenq).1 (fun eq => (zero eq).frame f.inputs)
  obtain ⟨ar,ae⟩ := f.kept regs aenq
  have same := paid.trans pay
  have kept := f.preserved hi
  have data : Frame AdminInput (sentRam u h) y.cpu.external :=
    fun p hp => (kept p hp).trans (f.inputs p hp).symm
  exact ⟨⟨out.ready.dma,lo,hi,ar,ae,ring,
    f.wireBytes.frame (by omega) (data.mono fun _ hp => .inl hp),
    fun eq => (zero eq).frame kept,fun eq => same.trans (credit eq),post⟩,
    arm,same,before.trace.snoc f.issued.edge ev⟩

end Kernel.Proofs.Direct.NicExec.Admin
