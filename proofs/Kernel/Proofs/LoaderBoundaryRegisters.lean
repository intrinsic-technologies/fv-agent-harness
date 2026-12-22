import Kernel.Proofs.LoaderBoundaryLive
import Kernel.Proofs.EgressRunRegisters
import Kernel.Proofs.HighCertWitness
import Kernel.Proofs.RunServiceCpuFrame

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b c : PlatformState} {o : StepObs} {t : BusCpu} {eff : Effect} {p : Addr}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem configMmio (hw : valid w) (hp : NicBar.ConfigBytes p) : MmioMemory w p := by
  left
  rw [nic_addr hw]
  change 0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000
  unfold NicBar.ConfigBytes Window at hp
  omega

theorem Issued.register (step : Issued e (raiseSignal (sig i) b) t eff)
    (hw : valid w) (empty : o.mmioWrites = []) : EgressRun.RegisterStep e sig i b c o := by
  have fr := step.frame
  rw [(raised_fields (sig i) b).2.2.2.2.1] at fr
  refine ⟨?_,_,step.uniform.1.ram,fr.mono ?_⟩
  · rw [empty]
    intro _ hit
    contradiction
  · intro p hp ws
    exact Footprint.mmio hw p (.inputs (.inl ws.input)) (configMmio hw hp)

variable [Kernel.Proofs.NetworkConfig]

theorem pauseRegister (pause : Console.Pause w e sig i b c o) :
    EgressRun.RegisterStep e sig i b c o := by
  constructor
  · rw [pause.tracked.quiet.2.2]
    intro _ hit
    contradiction
  cases pause with
  | enter _ trip =>
    apply RunService.cpu_frame (MacLog.Replays.pushes trip.uniformEnter.1 _ (Nmi.enter_bus _ _))
    intro p v mem hp
    obtain ⟨n,hn,eq⟩ := List.mem_map.mp
      (trip.trip.delivery.stores.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) mem))
    have bound := List.mem_range.mp hn
    change BitVec.ofNat 64 (0x1208fd8 + n) = p at eq
    rw [← eq] at hp
    unfold NicBar.ConfigBytes Window at hp
    rw [addr_nat (by omega)] at hp
    omega
  | leave _ trip =>
    apply RunService.cpu_frame (MacLog.Replays.unchanged trip.uniformLeave.1 rfl)
    rw [trip.trip.restore.stores]
    intro _ _ mem
    contradiction

theorem highRegister (h : HighCert.Trace D J w e sig i b c o) :
    EgressRun.RegisterStep e sig i b c o := by
  have empty := h.quiet.1.2.2
  cases h with
  | enter pre trip => exact pauseRegister (.enter pre.toReady trip)
  | leave pre trip => exact pauseRegister (.leave pre.toReady trip)
  | issue step =>
    obtain ⟨_,issued,_⟩ := step.bus
    have fr := issued.frame
    rw [(raised_fields _ _).2.2.2.2.1] at fr
    refine ⟨?_,_,issued.uniform.1.ram,fr.mono ?_⟩
    · rw [empty]
      intro _ hit
      contradiction
    · intro p hp target
      exact HighCert.Footprint.off_mmio step.ready.cpu.world p target.footprint
        (configMmio step.ready.cpu.world hp)

end Kernel.Proofs.Direct.LoaderBoundary
