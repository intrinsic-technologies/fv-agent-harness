import Kernel.Proofs.DmaRunBootHead
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.NicAdminLoadPlan
import Kernel.Proofs.NicBarVerified
import Kernel.Proofs.RunMacStart

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {m : Ram}
  {a x y z : PlatformState} {k j l h : Nat} {o : StepObs} {pc : Addr} {v : BitVec 32}
  {up : Bool} {off : Nat} {src : NicBar.Source}

namespace BootCheck

theorem ofFrame (events : ∀ u ∈ o.mmioWrites, u.offset ≠ Reg.devCtl)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m) (fr : Frame AcqArea x.cpu.external m) :
    BootCheck e sig k x y o := by
  refine ⟨events,?_⟩
  intro r eq markers
  rw [Option.some.inj (eq.symm.trans ret)]
  exact markers.frame fr

theorem noEvents (empty : o.mmioWrites = [])
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m) (fr : Frame AcqArea x.cpu.external m) :
    BootCheck e sig k x y o := by
  apply ofFrame _ ret fr
  rw [empty]
  intro _ mem
  contradiction

theorem replay (empty : o.mmioWrites = []) (log : MacLog.Replays e (raiseSignal (sig k) x))
    (miss : ∀ p u, (p,u) ∈ storesAt e (raiseSignal (sig k) x) → ¬ AcqArea p) :
    BootCheck e sig k x y o := by
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame log miss
  exact noEvents empty ret fr

variable [Kernel.Proofs.NetworkConfig]

theorem quiet (q : NicExec.Quiet w e sig k x y o) : BootCheck e sig k x y o := by
  have log := RunMac.quiet q
  refine replay q.tracked.quiet.2.2 log.replay ?_
  intro p u mem hp
  change 0x1602000 ≤ p.toNat ∧ p.toNat < 0x1602800 at hp
  rcases log.bound _ _ mem with ws|irq
  · unfold Workspace at ws
    omega
  · rw [InterruptFrame.inside] at irq
    omega

theorem load (q : NicAdmin.LoadCheck w e sig k x y o) : BootCheck e sig k x y o := by
  rcases q with irq | ⟨_,_,wit⟩
  · exact quiet irq.quiet
  · exact noEvents wit.tracked.quiet.2.2 wit.retired (.refl _)

end BootCheck

end Kernel.Proofs.Direct.DmaRun
