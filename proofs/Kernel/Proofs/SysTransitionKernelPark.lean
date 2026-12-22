import Kernel.Proofs.SysTransitionStoreTick
import Kernel.Proofs.HighCertMarked
import Kernel.Proofs.HighCertRegistered

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a c base : PlatformState} {o : StepObs} {D : Addr → Prop}
  {J : Addr → UInt8 → Prop}

theorem trace_bar (h : HighCert.Trace D J w e sig k a c o) :
    (raiseSignal (sig k) a).nic.cfg.mmioBase = w.nicMmioBase := by
  rw [(raised_fields (sig k) a).1]
  cases h with
  | issue step => exact step.ready.toReady.bar
  | enter hb _ _ => exact hb.toReady.bar
  | leave hb _ trip => rw [trip.trip.enter.timing.2.2.1,hb.toReady.bar]

theorem kernel_keep (h : HighCert.KernelSecure D J w e sig k a c o) (hw : valid w)
    (avoid : StoresAvoid ParkKeep e sig k a) :
    Frame ParkKeep a.cpu.external c.cpu.external := by
  obtain ⟨m,ret,fr⟩ := RunService.cpu_frame h.kernel.replays avoid
  exact fr.trans (device_frame_on h.kernel.edge ret h.kernel.trace.dma
    (trace_bar h.kernel.trace) fun _ hp => hp.nic hw)

theorem kernel_step (h : HighCert.KernelSecure D J w e sig k a c o) (hw : valid w)
    (avoid : StoresAvoid ParkKeep e sig k a) (skip : Registry.PC.skip a)
    (mx : FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p) (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    ParkStep w e sig base k a c o := by
  have before := park_before avoid h.kernel.replays
  have keep := kernel_keep h hw avoid
  refine ⟨NicAdmin.Mac.RestTick.quiet before h.live.quiet.2.2,
    ProcessRun.RoleStep.frame (keep.mono fun _ hp => .inr (.inr (.inr (.inl hp)))),skip,
    ⟨⟨h.kernel.priv.1,h.live.quiet.2.2,h.kernel.cpuDma dma,h.kernel.trace.registerStep⟩,?_,
      h.kernel.replays,before.skip.flag⟩,
    ⟨skip,fun q => LoaderSpan.word32 keep _ fun i hi => ?_⟩,mx⟩
  · refine RunService.cpu_frame h.kernel.replays fun p v mem hp => nic p v ?_ hp
    exact h.kernel.trace.journal mem (SlotModel.Workspace.device hw hp)
      fun hn => InterruptFrame.off_nic hw hn hp
  · refine .inr (.inr (.inr (.inr ⟨q,.inl ?_⟩)))
    unfold Window
    rw [pipe_byte q hi,pipe_nat]
    omega

end Kernel.Proofs.Direct.SlotModel.SysTransition
