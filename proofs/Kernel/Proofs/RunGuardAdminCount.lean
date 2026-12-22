import Kernel.Proofs.UserRunInterval
import Kernel.Proofs.RunServiceGuard

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def AdminCount (x : PlatformState) : Prop :=
  ¬ Tx.nicOffline KernelLinkMap.pinned x → memLoad x.cpu.external 0x62a9e0 16 = 11

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l : Nat} {o : StepObs} {i : Fin 16}

theorem AdminCount.stop (a : AdminCount x) (up : ¬ Tx.nicOffline KernelLinkMap.pinned x)
    (fr : Frame (Window 0x62a9e0 2) x.cpu.external y.cpu.external) :
    memLoad y.cpu.external 0x62a9e0 16 = 11 :=
  (fr.load (n := 16) (a := 0x62a9e0) ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩).trans (a up)

theorem AdminCount.offline (down : Tx.nicOffline KernelLinkMap.pinned y) : AdminCount y :=
  fun up => (up down).elim

theorem AdminCount.framed (a : AdminCount x)
    (fr : Frame (Window 0x62a9e0 2) x.cpu.external y.cpu.external)
    (down : Tx.nicOffline KernelLinkMap.pinned x → Tx.nicOffline KernelLinkMap.pinned y) :
    AdminCount y :=
  fun up => a.stop (fun off => up (down off)) fr

variable [Kernel.Proofs.NetworkConfig]

theorem AdminCount.user (a : AdminCount x) (log : UserRun.UserEdge w e sig b i k x y o) :
    AdminCount y := by
  apply a.framed
  · apply log.frame.mono
    intro p hp
    left
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    unfold Window at hp
    omega
  · have code : ∀ j : Fin 4, c6iMetalLayout.kernelCode.contains (MacLog.flagAddr j) := by decide
    exact fun off => (MacLog.flag_frame fun j => log.frame _ (.inl (code j))).trans off

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminCount.guarded (a : AdminCount x) (s : RunService.GuardedCpu w e sig k x y o)
    (edge : Edge e sig k x y o) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (fr : Frame (Window 0x62a9e0 2) x.cpu.external y.cpu.external) : AdminCount y :=
  a.framed fr (s.offline edge dma)

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminCount.journal (a : AdminCount x) (s : RunService.GuardedCpu w e sig k x y o)
    (edge : Edge e sig k x y o) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (skip : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) x) → ¬ Window 0x62a9e0 2 p) :
    AdminCount y := by
  apply a.guarded s edge dma
  obtain ⟨m,ret,fr⟩ := RunService.cpu_frame s.log skip
  refine fr.trans ((device_frame edge ret).mono ?_)
  intro p hp
  rw [(raised_fields _ _).1]
  unfold Ena.Config.writable Ena.Config.bar0Range
  rw [dma,Service.bar_base]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  unfold Window at hp
  omega

end Kernel.Proofs.Direct.NetRun
