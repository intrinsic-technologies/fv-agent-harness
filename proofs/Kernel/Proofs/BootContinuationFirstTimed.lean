import Kernel.Proofs.RunGuardFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Assembly

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {model x : PlatformState}
  {sig : SignalSchedule} {i cut : Nat} {up : Bool} {ip rsp entry sp : Addr}

theorem firstArrival
    (startup : Resume.Plan e sig (Assembly.Tick w e sig model) 0 model
      (Assembly.Chosen RunGuardCold.FirstStop w e sig model)) (stop : Resume.Ceases sig cut) :
    let tr := traceWith e sig model
    ∃ i, CoveredPrefix e sig model i ∧ Resume.SlotZero i (tr i) ∧
      Kernel.Proofs.Checked.FirstUser tr i ∧ Assembly.Chosen RunGuardCold.FirstStop w e sig model i (tr i) := by
  obtain ⟨i,_,cov,done,steps⟩ := startup.traced (b₀ := model) stop rfl covered_zero
  have slot := done.1.cpu.ready.slot
  refine ⟨i,cov,⟨slot.user.cpl,slot.active⟩,⟨slot.user.cpl,?_⟩,done⟩
  intro t lt user
  have impossible := (steps t (Nat.zero_le _) lt).kernel.symm.trans user
  contradiction

end Kernel.Proofs.Direct.BootPair
