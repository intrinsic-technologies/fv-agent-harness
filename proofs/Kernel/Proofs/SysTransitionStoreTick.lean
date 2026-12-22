import Kernel.Proofs.SysTransitionTrapGuard
import Kernel.Proofs.RunServiceGuard
import Kernel.Proofs.NicAdminMacRestStep
import Kernel.Proofs.FsRunEdges
import Kernel.Proofs.HighCertMarked
import Kernel.Proofs.HighCertRegistered
import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.RunMacDevice
import Kernel.Proofs.LoaderSpanRelocate
import Kernel.Proofs.InterruptFrameMemory
import Kernel.Proofs.ProcessRingsRows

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
  {J : Addr → UInt8 → Prop} {K : Addr → Prop} {p : Addr}

def ParkKeep (p : Addr) : Prop :=
  (∃ j : Fin 24, p = MacLog.filterAddr j) ∨ Window 0x62a9c6 6 p ∨ Window 0x62a9d8 4 p ∨
    ProcessRun.RoleBytes p ∨
    ∃ q : Fin 4, Window (Transport.pipeAddr KernelLinkMap.pinned q.val).toNat 4 p ∨ BootRow q p

def StoresAvoid (K : Addr → Prop) (e : PlatformEnv) (sig : SignalSchedule) (k : Nat)
    (a : PlatformState) : Prop :=
  ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) a) → ¬ K p

omit [Kernel.Proofs.NetworkConfig] in
theorem pipe_nat (q : Fin 4) :
    (Transport.pipeAddr KernelLinkMap.pinned q.val).toNat = 0x212960 + 4120 * q.val := by
  have := q.isLt
  change (BitVec.ofNat 64 (0x212960 + 4120 * q.val)).toNat = _
  exact addr_nat (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem pipe_byte (q : Fin 4) {i : Nat} (hi : i < 4) :
    (Transport.pipeAddr KernelLinkMap.pinned q.val + BitVec.ofNat 64 i).toNat =
      0x212960 + 4120 * q.val + i := by
  have := q.isLt
  change (BitVec.ofNat 64 (0x212960 + 4120 * q.val) + BitVec.ofNat 64 i).toNat = _
  rw [← BitVec.ofNat_add,addr_nat (by omega)]

omit [Kernel.Proofs.NetworkConfig] in
theorem filter_nat (j : Fin 24) : (MacLog.filterAddr j).toNat = 0x20c3c0 + j.val := by
  have := j.isLt
  change (0x20c3c0#64 + BitVec.ofNat 64 j.val).toNat = _
  rw [← BitVec.ofNat_add,addr_nat (by omega)]

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkKeep.bounds (hp : ParkKeep p) : 0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x62a9dc := by
  rcases hp with ⟨j,rfl⟩ | hw | hw | ⟨i,hw⟩ | ⟨q,hw⟩
  · rw [filter_nat]
    omega
  · unfold Window at hw
    omega
  · unfold Window at hw
    omega
  · have := i.isLt
    unfold Window at hw
    omega
  · have := q.isLt
    rcases hw with hw | hw
    · unfold Window at hw
      rw [pipe_nat] at hw
      omega
    · have := hw.bounds
      omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkKeep.nmi (hp : ParkKeep p) : ¬ NmiFrameBytes awsInterruptProfile p := by
  have := hp.bounds
  rw [InterruptFrame.inside]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkKeep.nic (hw : valid w) (hp : ParkKeep p) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  have := hp.bounds
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem pause_avoid (q : Trap.Interruption w e sig k a c o)
    (nmi : ∀ p, K p → ¬ NmiFrameBytes awsInterruptProfile p) : StoresAvoid K e sig k a :=
  fun p v mem hp => nmi p hp (HighCert.trapStores q p v mem)

theorem trap_bar (h : HighCert.TrapSecure D J w e sig k a c o) :
    (raiseSignal (sig k) a).nic.cfg.mmioBase = w.nicMmioBase := by
  rw [(raised_fields (sig k) a).1]
  cases h with
  | issue t _ => exact t.ready.toReady.bar
  | pause p =>
    cases p with
    | enter step => exact step.before.bar
    | leave step => rw [step.trip.enter.timing.2.2.1,step.before.bar]

theorem trap_keep (h : HighCert.TrapSecure D J w e sig k a c o) (hw : valid w)
    (avoid : StoresAvoid ParkKeep e sig k a) :
    Frame ParkKeep a.cpu.external c.cpu.external := by
  obtain ⟨m,ret,fr⟩ := RunService.cpu_frame h.replays avoid
  exact fr.trans (device_frame_on h.edge ret h.dma (trap_bar h) fun _ hp => hp.nic hw)

omit [Kernel.Proofs.NetworkConfig] in
theorem park_before (avoid : StoresAvoid ParkKeep e sig k a)
    (log : MacLog.Replays e (raiseSignal (sig k) a)) :
    RunMac.BeforeStore e (raiseSignal (sig k) a) :=
  ⟨log,fun j _ mem => avoid _ _ mem (.inl ⟨j,rfl⟩),
    RunMac.Skip.ofWindows fun p v mem =>
      ⟨fun hw => avoid p v mem (.inr (.inl hw)),fun hw => avoid p v mem (.inr (.inr (.inl hw)))⟩⟩

structure ParkStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  rest : NicAdmin.Mac.RestTick w e sig base k a c o
  roles : ProcessRun.RoleStep a c
  skip : Registry.PC.skip a
  cpu : RunService.GuardedCpu w e sig k a c o
  channel : FsRun.ChannelEdge a c
  mxcsr : FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR

theorem park_step (h : HighCert.TrapSecure D J w e sig k a c o) (hw : valid w)
    (avoid : StoresAvoid ParkKeep e sig k a) (skip : Registry.PC.skip a)
    (mx : FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p) (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    ParkStep w e sig base k a c o := by
  have before := park_before avoid h.replays
  have keep := trap_keep h hw avoid
  refine ⟨NicAdmin.Mac.RestTick.quiet before h.live.quiet.2.2,
    ProcessRun.RoleStep.frame (keep.mono fun _ hp => .inr (.inr (.inr (.inl hp)))),skip,
    ⟨⟨h.priv.1,h.live.quiet.2.2,h.cpuDma dma,h.registerStep⟩,?_,h.replays,before.skip.flag⟩,
    ⟨skip,fun q => LoaderSpan.word32 keep _ fun i hi => ?_⟩,mx⟩
  · refine RunService.cpu_frame h.replays fun p v mem hp => nic p v ?_ hp
    exact h.journal mem (SlotModel.Workspace.device hw hp) fun hn => InterruptFrame.off_nic hw hn hp
  · refine .inr (.inr (.inr (.inr ⟨q,?_⟩)))
    unfold Window
    rw [pipe_byte q hi,pipe_nat]
    omega

end Kernel.Proofs.Direct.SlotModel.SysTransition
