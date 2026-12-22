import Kernel.Proofs.ProcessRingsRows
import Kernel.Proofs.SysTransitionStoreTick

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a c base : PlatformState} {o : StepObs} {D : Addr → Prop}
  {J : Addr → UInt8 → Prop} {p : Addr}

theorem NonRow.filter (j : Fin 24) : NonRow ParkKeep (MacLog.filterAddr j) := by
  refine ⟨.inl ⟨j,rfl⟩,fun hit => ?_⟩
  have := hit.bounds
  rw [filter_nat] at this
  omega

theorem NonRow.role (h : ProcessRun.RoleBytes p) : NonRow ParkKeep p := by
  refine ⟨.inr (.inr (.inr (.inl h))),fun hit => ?_⟩
  have := hit.bounds
  obtain ⟨i,win⟩ := h
  have := i.isLt
  unfold Window at win
  omega

theorem NonRow.used (q : Fin 4) {i : Nat} (hi : i < 4) :
    NonRow ParkKeep (Transport.pipeAddr KernelLinkMap.pinned q.val + BitVec.ofNat 64 i) := by
  refine ⟨.inr (.inr (.inr (.inr ⟨q,.inl ?_⟩))),?_⟩
  · unfold Window
    rw [pipe_byte q hi,pipe_nat]
    omega
  · rintro ⟨r,hit⟩
    unfold BootRow Window at hit
    rw [pipe_byte q hi] at hit
    by_cases eq : q.val = r.val <;> omega

theorem NonRow.before (avoid : StoresAvoid (NonRow ParkKeep) e sig k a)
    (log : MacLog.Replays e (raiseSignal (sig k) a)) :
    RunMac.BeforeStore e (raiseSignal (sig k) a) := by
  refine ⟨log,fun j _ mem => avoid _ _ mem (NonRow.filter j),RunMac.Skip.ofWindows ?_⟩
  intro q v mem
  constructor
  · intro win
    refine avoid q v mem ⟨.inr (.inl win),fun row => ?_⟩
    have := row.bounds
    unfold Window at win
    omega
  · intro win
    refine avoid q v mem ⟨.inr (.inr (.inl win)),fun row => ?_⟩
    have := row.bounds
    unfold Window at win
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem NonRow.parkStep (h : HighCert.TrapSecure D J w e sig k a c o) (hw : valid w)
    (avoid : StoresAvoid (NonRow ParkKeep) e sig k a) (skip : Registry.PC.skip a)
    (mx : FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p) (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    ParkStep w e sig base k a c o := by
  have before := NonRow.before avoid h.replays
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame h.replays avoid
  have keep := fr.trans (device_frame_on h.edge ret h.dma (trap_bar h) fun _ hp => hp.1.nic hw)
  refine ⟨NicAdmin.Mac.RestTick.quiet before h.live.quiet.2.2,
    ProcessRun.RoleStep.frame (keep.mono fun _ hp => NonRow.role hp),skip,
    ⟨⟨h.priv.1,h.live.quiet.2.2,h.cpuDma dma,h.registerStep⟩,?_,h.replays,before.skip.flag⟩,
    ⟨skip,fun q => LoaderSpan.word32 keep _ fun _ hi => NonRow.used q hi⟩,mx⟩
  refine RunService.cpu_frame h.replays fun p v mem hp => nic p v ?_ hp
  exact h.journal mem (SlotModel.Workspace.device hw hp) fun hn => InterruptFrame.off_nic hw hn hp

end Kernel.Proofs.Direct.SlotModel.SysTransition
