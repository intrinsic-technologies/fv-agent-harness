import Kernel.Proofs.RunServiceResume
import Kernel.Proofs.SysTransitionResume
import Kernel.Proofs.EgressRunRegisterReturn

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (FastResult FastSelection Reloaded procWord CanResume)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h : Nat} {o : StepObs} {i : Fin 16} {f ret : Addr}
  {u v : View} {p : Addr}

theorem DriverWord.range (hp : DriverWord p) : 0x62a9d8 ≤ p.toNat ∧ p.toNat < 0x62a9ec := by
  rcases hp with count | ⟨n,rfl⟩
  · unfold CounterBytes Window at count
    omega
  · change 0x62a9d8 ≤ (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 n.val).toNat ∧
      (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 n.val).toNat < 0x62a9ec
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
    omega

theorem DriverWord.input (hp : DriverWord p) : Inputs p :=
  .inl (.inl hp.bss)

theorem DriverWord.outside (hp : DriverWord p) (i : Fin 16) :
    SlotModel.Schedule.OutsideRestore i p := by
  have := hp.range
  unfold SlotModel.Schedule.OutsideRestore Schedule.OutsideTF Window Schedule.stackTF
  rw [SlotModel.Schedule.mode_nat]
  simp only [BitVec.reduceToNat]
  omega

theorem restore_frame (result : Reloaded i ret u v) : Frame DriverWord u.ram v.ram := by
  obtain ⟨z,saved,done⟩ := result.copied
  rw [done.ram]
  exact saved.frame.mono fun _ hp => hp.outside i

variable [Kernel.Proofs.NetworkConfig]

theorem fast_frame (hw : valid w) (mt : Matches u (view x))
    (result : FastResult w x i ret u y) : Frame DriverWord x.cpu.external y.cpu.external := by
  obtain ⟨z,v,copied,last,out⟩ := result.last
  intro p hp
  have input := hp.input
  exact (out.frame p (Inputs.stable hw input)).trans
    ((last.mem p input).trans (((restore_frame copied) p hp).trans (mt.mem p input).symm))

theorem CpuDma.exit (s : SlotModel.ExitStep w e sig i f k x y o) : CpuDma e sig k x := by
  rcases s with h | h
  · exact .kernel h
  · exact (DriverStep.sysret h).cpu

end Kernel.Proofs.Direct.RunService
