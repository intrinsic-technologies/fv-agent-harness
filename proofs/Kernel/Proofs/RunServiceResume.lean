import Kernel.Proofs.SysTransitionNullPlan
import Kernel.Proofs.RunServiceReturn

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SysTransition.FromTrap (ResumeStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h : Nat} {o : StepObs} {i : Fin 16} {f : Addr}

theorem DriverWord.bss {p : Addr} (hp : DriverWord p) : inBSS p := by
  rcases hp with counter | ⟨n,rfl⟩
  · exact counter_bss counter
  · exact MacLog.flag_bss n

theorem DriverStep.delivery (priv : x.cpu.CPL = 0) (empty : o.mmioWrites = [])
    (log : MacLog.Replays e (raiseSignal (sig k) x))
    (irq : Resume.Delivery w e sig k x y o) : DriverStep e sig k x y o := by
  refine ⟨priv,empty,.enter log irq,log,?_,⟨?_,cpu_frame log ?_⟩⟩
  · intro p v mem hp
    obtain ⟨n,hn,eq⟩ := List.mem_map.mp
      (irq.stores.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) mem))
    have bound := List.mem_range.mp hn
    change BitVec.ofNat 64 (0x1208fd8 + n) = p at eq
    have loc := hp.bss
    unfold inBSS at loc
    rw [← eq,addr_nat (by omega)] at loc
    omega
  · rw [empty]
    intro _ bad
    contradiction
  · intro p v mem config
    have frame := perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
      (by decide) (by decide) irq.stores p v mem
    rw [InterruptFrame.inside] at frame
    unfold NicBar.ConfigBytes Window at config
    omega

theorem DriverStep.noStores (priv : x.cpu.CPL = 0) (empty : o.mmioWrites = [])
    (log : MacLog.Replays e (raiseSignal (sig k) x))
    (none : storesAt e (raiseSignal (sig k) x) = []) : DriverStep e sig k x y o := by
  refine ⟨priv,empty,.noStores log none,log,?_,⟨?_,cpu_frame log ?_⟩⟩
  · rw [none]
    intro _ _ mem
    contradiction
  · rw [empty]
    intro _ bad
    contradiction
  · rw [none]
    intro _ _ bad
    contradiction

variable [Kernel.Proofs.NetworkConfig]

theorem DriverStep.trapPause (p : SlotModel.Trap.Interruption w e sig k x y o) :
    DriverStep e sig k x y o := by
  have priv := p.priv.1
  have empty := p.live.quiet.2.2
  have log := p.replays
  cases p with
  | enter q => exact .delivery priv empty log q.trip.delivery
  | leave q => exact .noStores priv empty log q.trip.restore.stores

theorem DriverStep.kernelPause (p : SlotModel.KernelInterruption w e sig k x y o) :
    DriverStep e sig k x y o := by
  have priv := p.priv.1
  have empty := p.live.quiet.2.2
  have log := p.replays
  cases p with
  | enter q => exact .delivery priv empty log q.trip.delivery
  | leave q => exact .noStores priv empty log q.trip.restore.stores

theorem DriverStep.resume (s : ResumeStep w e sig i f k x y o) : DriverStep e sig k x y o := by
  have priv := s.priv
  have empty := s.live.quiet.2.2
  have log := s.replays
  cases s with
  | pause p => exact .trapPause p
  | sysret _ q => exact .noStores priv empty log q.bus.stores

theorem DriverStep.sysret (s : SlotModel.ReturnStep w e sig i f k x y o) :
    DriverStep e sig k x y o := by
  have priv := s.priv
  have empty := s.live.quiet.2.2
  have log := s.replays
  cases s with
  | pause p => exact .kernelPause p
  | sysret _ q => exact .noStores priv empty log q.bus.stores

end Kernel.Proofs.Direct.RunService
