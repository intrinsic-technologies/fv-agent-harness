import Kernel.Proofs.ProcessOutExecFiles
import Kernel.Proofs.AssemblyExecBody
import Kernel.Proofs.HighCopyPool
import Kernel.Proofs.RunServiceCpuFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
open ProcessFiles (poolOutside)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {o : StepObs} {i : Fin 16}

private theorem slotPool {J : Addr → UInt8 → Prop}
    (hw : valid w) (tr : SlotModel.HighCert.KernelTrace (fun _ => False) J w e sig k a c o)
    (slot : ∀ {p v}, J p v → (c6iMetalLayout.slotRange i).contains p) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external := by
  have miss : SlotModel.SysTransition.StoresAvoid c6iMetalLayout.ramfsPool.contains e sig k a := by
    intro p v mem hp
    have outer := poolOutside hw hp
    have log := slot (tr.trace.journal mem outer.2 outer.1.1)
    have lo := Nat.le_trans (c6iMetalLayout_slotBounds i).1 log.1
    have hi : p.toNat < 47 * 2^30 := hp.2
    exact (Nat.not_lt_of_ge lo) hi
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame tr.replays miss
  exact fr.trans (device_frame_on tr.edge ret tr.trace.dma
    (SlotModel.SysTransition.trace_bar tr.trace) (Direct.HighCopy.PoolBacked.off_nic hw))

theorem bodyPool (hw : valid w) (h : ExecBodyStep w e sig b i k a c o) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external := by
  have ordinary (step : SlotModel.KernelChecked w e sig k a c o) :=
    (SlotModel.ClockRow.checkedOutside step).mono (Q := c6iMetalLayout.ramfsPool.contains)
      fun _ hp => poolOutside hw hp
  rcases h with (leaf | reload) | (leaf | ⟨r,hr,page⟩) | ((leaf | copy) | segment)
  · exact ordinary leaf.1.1.kernel
  · exact reload.1.frame.mono fun _ hp => (poolOutside hw hp).1
  · exact ordinary leaf.1.1.kernel
  · refine slotPool (i := i) hw page.1.1.1.1 ?_
    rintro p v ⟨u,hu,rfl,rfl⟩
    have small := Direct.RoleLoader.stack_small hr
    apply small.frame_byte i
    have := small.frame_hi i
    unfold Window bump
    rw [addr_sum _ _ (by omega)]
    omega
  · exact ordinary leaf.1.1.kernel
  · exact slotPool (i := i) hw (ExecElfTick.secure (ExecCopyTickS.old copy).1.tame).kernel
      (fun hit => hit.2)
  · rcases segment.1.1.1.launch with step | step
    · exact ordinary step
    · exact step.frame.mono fun _ hp => (poolOutside hw hp).1.2

end Kernel.Proofs.Direct.ProcessOutside.Exec
