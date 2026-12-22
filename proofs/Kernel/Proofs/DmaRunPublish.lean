import Kernel.Proofs.DmaRunSetupStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open EgressRun (Registered)
open RunService (CpuDma CounterBytes counter_input BootRx)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j : Nat} {o : StepObs} {pc next : Addr} {v : BitVec 32}

theorem flag_path (out : NicExec.FlagResult w e sig pc next v k x j y) :
    Span e sig (NicExec.FlagStep w e sig pc v) k x j y := by
  obtain ⟨l,z,obs,rfl,path,_,_,edge,hit⟩ := out.last
  exact (path.map fun _ _ _ _ _ irq => Or.inl irq).snoc edge (.inr hit)

theorem registered_flag (regs : Registered x) (out : NicExec.FlagResult w e sig pc next v k x j y) :
    Registered y :=
  regs.through (flag_path out) fun q => (SetupStep.flag q).2

theorem flag_dma (hit : NicExec.FlagStep w e sig pc v k x y o) : CpuDma e sig k x := by
  rcases hit with irq | wr
  · exact quiet_dma irq.quiet
  refine ⟨_,wr.retired,(NicExec.flagKeep _ _).mono ?_⟩
  intro p hp
  have lo : 0x1600000 ≤ p.toNat := hp.1
  unfold Window
  omega

theorem flag_bar (hit : NicExec.FlagStep w e sig pc v k x y o) : Console.BarFrame e sig k x := by
  rcases hit with irq | wr
  · exact Console.quiet_bar irq.quiet
  refine ⟨wr.before.precise.ready.events,_,wr.retired,(NicExec.flagKeep _ _).mono ?_⟩
  intro p hp
  have lo := hp.1
  change x.nic.cfg.mmioBase.toNat ≤ p.toNat at lo
  rw [Service.bar_base] at lo
  change 0xa8000000 ≤ p.toNat at lo
  unfold Window
  omega

end Kernel.Proofs.Direct.DmaRun
