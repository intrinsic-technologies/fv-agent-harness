import Kernel.Proofs.ProcessOutScheduleReturn
import Kernel.Proofs.ProcessOutSchedulePool
import Kernel.Proofs.ProcessSwitchRestart
import Kernel.Proofs.ProcessOutsideVisits

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open SlotModel.FaultDispatch (ExitStack)
open SlotModel.ProcessRun (OrphanEntry exitStatus)
open SlotModel.SysTransition (BadStart Reschedule)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Return SlotModel.SysTransition.fault_bad
leaf_journal_at Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Return Kernel.Proofs.Registry.PC.Journal.badFault
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Return SlotModel.ProcessRun.exit_restore
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Return SlotModel.SysTransition.BadStart.reschedule

namespace Reject
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {f g z u a c : PlatformState} {k : Nat} {o : StepObs} {i : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem input (q : Addr) (h : Return.kept q) : Inputs q :=
  h.elim Registry.PC.Journal.kept_input (Return.input q)

theorem kernelFrame (hw : valid w) (s : ScanLog.KernelTick Return.kept w e sig k a c o) :
    Frame PoolBytes a.cpu.external c.cpu.external := by
  rintro p (tbl|pool)
  · exact s.frame p (Return.table tbl)
  exact kernelPool hw s.kernel p pool

theorem trapFrame (hw : valid w) (s : ScanLog.TrapTick Return.kept w e sig k a c o) :
    Frame PoolBytes a.cpu.external c.cpu.external := by
  rintro p (tbl|pool)
  · exact s.control.1.1.1.2.2 p (Return.table tbl)
  exact trapPool hw s.control.1.1.1.1 p pool

omit [Kernel.Proofs.NetworkConfig] in
theorem update {m r : Ram} (fr : Frame PoolBytes m r) : ProcessFiles.Update m r :=
  metadata (fr.mono fun _ hp => .inl (.inl hp))

theorem pop (exit : BadStart i (view f) (view g))
    (out : OrphanEntry w e i 0x123ff00 0x200dc1 g z)
    (pc : u.cpu.RIP = 0x201077) (sp : u.cpu.GPR[4] = 0x123ff00)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view g)))
      u.cpu.external) :
    Return.Cert 11 (view u) (fun v => Reschedule v ∧ v.ram = u.cpu.external) := by
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have saved := SlotModel.ProcessRun.Orphan.final_saved stack mem out.saved
  have outer := SlotModel.ProcessRun.Orphan.final_outer stack mem out.stack
  have fr : Frame (Window 0x123ff48 8) g.cpu.external u.cpu.external := by
    apply outer.mono
    intro p hp
    change 0x123ff28 ≤ p.toNat ∧ p.toNat < 0x1240000
    unfold Window at hp
    omega
  have rest := Return.Checked.SlotModel.ProcessRun.exit_restore
    (x := view u) pc sp stack.area (by decide) saved
  refine LoaderBoundary.AvoidCert.bind (k := 5) rest ?_
  intro v ret
  exact LoaderBoundary.AvoidCert.weaken
    (Return.Checked.SlotModel.SysTransition.BadStart.reschedule exit ret fr)
    fun _ done => ⟨done.1,done.2.trans ret.ram⟩

end Reject
end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
