import Kernel.Proofs.NanoTimeComplete
import Kernel.Proofs.NanoTimeFootprint
import Kernel.Proofs.RunServiceCounters
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.RunServiceCpuFrameDma

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.Schedule (OutsideTF procTF_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {model b c d : PlatformState} {u : Fin 16} {ip : Addr}
variable {i j k q l h : Nat} {o : StepObs}

theorem clockDma (step : ClockStep w e sig model i j k u (view b) l c d o) :
    RunService.CpuDma e sig l c := by
  apply RunService.cpu_frame step.kernel.replays
  intro p v mem hp
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 at hp
  have notWork : ¬ Workspace p := by
    intro inside
    have := inside.bounds
    omega
  have notNmi : ¬ NmiFrameBytes awsInterruptProfile p := by
    rw [InterruptFrame.inside]
    omega
  have hit := (step.kernel.trace.journal mem notWork notNmi).target.address.slot
  have high := (UserState.slot_high hit).1
  omega

theorem Scheduled.inputs (out : Scheduled w e sig model i j k u ip b q c) :
    Frame (fun p => intact 0x123fed8 p ∧ SysTransition.OutsideCall u p)
      b.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,reply,stored⟩ := out.answer
  apply reply.frame.trans (stored.frame.mono ?_)
  intro p hp
  refine ⟨hp.1.1,?_⟩
  have off := hp.2.1
  unfold OutsideTF Window at off
  rw [procTF_nat] at off
  rw [SysTransition.rax_nat]
  unfold Window
  omega

theorem Scheduled.counters (out : Scheduled w e sig model i j k u ip b q c) :
    Frame RunService.CounterBytes b.cpu.external c.cpu.external := by
  apply out.inputs.mono
  intro p hp
  refine ⟨⟨RunService.counter_input hp,?_⟩,?_⟩
  · change ¬ Window 0x123fe80 152 p
    unfold RunService.CounterBytes Window at hp
    unfold Window
    omega
  · unfold SysTransition.OutsideCall OutsideTF Window
    rw [procTF_nat]
    unfold RunService.CounterBytes Window at hp
    omega

theorem Scheduled.online (out : Scheduled w e sig model i j k u ip b q c) :
    ramReadU32 c.cpu.external MacLog.flag = ramReadU32 b.cpu.external MacLog.flag := by
  apply MacLog.flag_frame
  intro f
  apply out.inputs
  have pos : (MacLog.flagAddr f).toNat = 0x62a9d8 + f.val := by
    change (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 f.val).toNat = _
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
  refine ⟨⟨.inl (.inl (MacLog.flag_bss f)),?_⟩,?_⟩
  · change ¬ Window 0x123fe80 152 (MacLog.flagAddr f)
    unfold Window
    omega
  · unfold SysTransition.OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
