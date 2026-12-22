import Kernel.Proofs.UserCopyNoEntryRule
import Kernel.Proofs.AssemblyVisitPrefix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

copy_row_replay [] in
  Kernel.Proofs.Direct.NetRun.DenialVisit.QueueRow
  Kernel.Proofs.Direct.NetRun.DenialVisit.ordinaryCallPlan

theorem queueOf {accepts : RowTest} {stop : RowPost}
    (path : Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.NetRun.DenialVisit.QueueRow accepts stop) :
    QueueRow accepts stop := by
  intro w e sig b k i n ip entry call ok qc
  obtain ⟨m,pos,plan⟩ := path entry call ok qc
  have actual := offTrace plan rfl call.covered (fun t => t.2)
  exact ⟨m,pos,actual.map fun _ _ _ _ _ s => ⟨s.1.1,s.2⟩⟩

end Kernel.Proofs.Direct.CopyGuard
