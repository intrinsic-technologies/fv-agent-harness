import Kernel.Proofs.RunServiceCpuDma
import Kernel.Proofs.RunServiceRingRule
import Kernel.Proofs.RunNmiRegistered
import Kernel.Proofs.EgressRunRegisterKernel
import Kernel.Proofs.RunServiceLoad

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y d : PlatformState} {k j h : Nat} {o r : StepObs} {i : Fin 16}

def DriverWord (p : Addr) : Prop := CounterBytes p ∨ ∃ n, p = MacLog.flagAddr n

structure DriverStep (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  priv : x.cpu.CPL = 0
  empty : o.mmioWrites = []
  cpu : CpuDma e sig k x
  log : MacLog.Replays e (raiseSignal (sig k) x)
  keep : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) x) → ¬ DriverWord p
  register : EgressRun.RegisterStep e sig k x y o

omit [Kernel.Proofs.NetworkConfig] in
theorem DriverStep.protect (s : DriverStep e sig k x y o) : DmaRun.Protected e sig k x y o :=
  s.cpu.protect s.priv s.empty s.log fun f _ mem => s.keep _ _ mem (.inr ⟨f,rfl⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem DriverStep.frame (s : DriverStep e sig k x y o)
    (step : Edge e sig k x y o) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) :
    Frame DriverWord x.cpu.external y.cpu.external := by
  obtain ⟨m,ret,fr⟩ := cpu_frame s.log s.keep
  refine fr.trans ((device_frame step ret).mono ?_)
  intro p hp
  have loc : inBSS p := by
    rcases hp with counter | ⟨f,rfl⟩
    · exact counter_bss counter
    · exact MacLog.flag_bss f
  unfold inBSS at loc
  rw [(raised_fields _ _).1]
  unfold Ena.Config.writable Ena.Config.bar0Range
  rw [dma,Service.bar_base]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Scheduled.driverFrame (a : Scheduled e sig b k x)
    (path : Span e sig (DriverStep e sig) k x j y) :
    Frame CounterBytes x.cpu.external y.cpu.external ∧
    (Tx.nicOffline KernelLinkMap.pinned x → Tx.nicOffline KernelLinkMap.pinned y) := by
  have fr := (path.fold (fun _ u => u.nic.cfg.dma = c6iMetalLayout.nicDma ∧
      Frame DriverWord x.cpu.external u.cpu.external) ⟨a.dma,.refl _⟩ fun _ _ _ _ pre edge chk =>
        ⟨by rw [edge.timing.2.2.1,pre.1],pre.2.trans (chk.frame edge pre.1)⟩).2
  exact ⟨fr.mono fun _ hp => .inl hp,
    fun off => (MacLog.flag_frame fun f => fr _ (.inr ⟨f,rfl⟩)).trans off⟩

theorem Between.driver (a : Between e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (path : Span e sig (DriverStep e sig) k x j y) : Between e sig b h j y := by
  obtain ⟨fr,down⟩ := a.toScheduled.driverFrame path
  exact a.through hb cov path (fun chk =>
    ⟨chk.priv,chk.cpu.preserves chk.empty chk.register,chk.empty⟩) fr down

theorem Runtime.driver (a : Runtime e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (path : Span e sig (DriverStep e sig) k x j y) : Runtime e sig b h j y := by
  obtain ⟨fr,down⟩ := a.toScheduled.driverFrame path
  exact a.through hb cov path (fun chk =>
    ⟨chk.protect,chk.cpu.preserves chk.empty chk.register⟩) fr down

theorem DriverStep.nmi (irq : RunNmi.UserRoundTrip i w e sig k x d y o r) :
    Span e sig (DriverStep e sig) (k+1) d (k+2) y := by
  refine .snoc (.zero _ _) irq.trip.leave ⟨irq.landing.1,irq.trip.restore.quiet.2.2,
    .noStores irq.leaveReplays irq.trip.restore.stores,irq.leaveReplays,?_,
    (RunNmi.registerSteps irq.trip irq.enterReplays irq.leaveReplays).2⟩
  rw [irq.trip.restore.stores]
  intro _ _ mem
  contradiction

theorem Unused.nmi (a : Unused e sig b k x) (hb : Booted pin w e b)
    (irq : RunNmi.UserRoundTrip i w e sig k x d y o r) : Unused e sig b (k+2) y :=
  (a.edge hb irq.trip.enter irq.trip.delivery.quiet.2.2).edge hb
    irq.trip.leave irq.trip.restore.quiet.2.2

end Kernel.Proofs.Direct.RunService
