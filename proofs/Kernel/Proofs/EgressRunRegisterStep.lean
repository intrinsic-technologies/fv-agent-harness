import Kernel.Proofs.NicBarSlotPlan
import Kernel.Proofs.UserRunOutcome
import Kernel.Proofs.HighCertSlotWitness
import Kernel.Proofs.EgressRunRegisters
import Kernel.Proofs.RunServiceCpuFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions
open NicBar (ConfigBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j : Nat} {x y : PlatformState} {o : StepObs}
  {i : Fin 16} {t : BusCpu} {next : Addr} {off : Nat} {src : BitVec 3}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem RegisterStep.user (hw : valid w) (empty : barEvents x.nic.cfg x.cpu.external = [])
    (ret : UserRun.Retired w e sig k x i t) :
    let out := complete e (raiseSignal (sig k) x) t
    RegisterStep e sig k x out.1 out.2 := by
  refine ⟨?_,_,ret.step.ram,(Service.bar_support hw x.nic.cfg ret.writes.nic).mono
    fun _ hp => (config_rest x.nic.cfg hp).1⟩
  rw [UserRun.mmio_empty hw empty ret.writes]
  intro _ hit
  contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem Registered.user (h : Registered x) (hw : valid w)
    (empty : barEvents x.nic.cfg x.cpu.external = [])
    (ret : UserRun.Retired w e sig k x i t) :
    Registered (complete e (raiseSignal (sig k) x) t).1 :=
  h.edge ret.step.retire (.user hw empty ret)

theorem RegisterStep.slot (ret : NicBar.SlotRetirement w e sig next off src k x y o)
    (hit : off ∈ triggers) (safe : off ≠ Reg.devCtl) : RegisterStep e sig k x y o := by
  refine ⟨?_,_,ret.ram,(NicBar.control_store _ _ (trigger_other hit)).mono fun _ => Or.inl⟩
  rw [ret.trigger hit]
  intro ev mem
  split at mem
  · contradiction
  · rw [List.mem_singleton.mp mem]
    exact safe

theorem Registered.slot (h : Registered x) (ret : NicBar.SlotRetirement w e sig next off src k x y o)
    (hit : off ∈ triggers) (safe : off ≠ Reg.devCtl) : Registered y := by
  have checked := RegisterStep.slot ret hit safe
  obtain ⟨t,issue,rfl,rfl⟩ := ret.bus
  exact h.edge issue.step.retire checked

omit [Kernel.Proofs.NetworkConfig] in
private theorem outside {p : Addr} (hp : ConfigBytes p) : ¬ SlotModel.Workspace p := by
  intro bad
  have := bad.bounds
  unfold ConfigBytes Window at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem scratch {p : Addr} (hp : ConfigBytes p) :
    ¬ NmiFrameBytes awsInterruptProfile p := by
  rw [InterruptFrame.inside]
  unfold ConfigBytes Window at hp
  omega

theorem RegisterStep.high (step : SlotModel.HighCert.Trace D J w e sig k x y o)
    (away : ∀ p v, J p v → ¬ ConfigBytes p) : RegisterStep e sig k x y o := by
  refine ⟨?_,RunService.cpu_frame step.replays ?_⟩
  · rw [step.quiet.1.2.2]
    intro _ hit
    contradiction
  · intro p v mem hp
    exact away p v (step.journal mem (outside hp) (scratch hp)) hp

end Kernel.Proofs.Direct.EgressRun
