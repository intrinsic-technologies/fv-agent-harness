import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.AssemblyExecDecision
import Kernel.Proofs.AssemblyExecEndpoints
import Kernel.Proofs.FamilyExecQueueFailure
import Kernel.Proofs.FamilyExecQueueRefusalSpan
import Kernel.Proofs.FamilyExecValidatorReply
import Kernel.Proofs.FamilyExecCommitReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalEntry ServiceVisits Transfer)
open Assembly.Slice (ExecStop ExecClosed)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre (ExecSpan PreCheck PreResult outsidePre)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {j k l n : Nat} {ip : Addr}

theorem refusalTransfer
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 23)
    (actual : traceWith e sig b l = c) (priv : c.cpu.CPL = 0)
    (fr : Frame (fun p => Inputs p ∧ outsidePre i p)
      (traceWith e sig b j).cpu.external c.cpu.external) :
    Transfer (traceWith e sig b) j l := by
  have keep := (CommitInput.frames fr).2
  rintro v (refused | ⟨waiting,other⟩) _
  · rcases refused.2.2 with (hr | hr) | hr <;> rw [hr] at nr <;> contradiction
  have ne : v ≠ i := by
    intro eq
    subst v
    exact other ⟨ent.origin.entered.1,ent.origin.entered.2.1⟩
  rw [actual]
  refine ⟨fun active => ?_,fun _ => ⟨(keep.state ne).trans waiting.1,
    keep.pendingKept v ne waiting.1 waiting.2⟩⟩
  have bad := active.1
  rw [priv] at bad
  contradiction

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
