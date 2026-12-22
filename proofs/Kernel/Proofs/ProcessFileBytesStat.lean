import Kernel.Proofs.ProcessFileBytesStatFollow
import Kernel.Proofs.ProcessFileBytesQueries
import Kernel.Proofs.ProcessOutRenameResolvePlan

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 32000
set_option maxHeartbeats 7000000

namespace Kernel.Proofs.Direct.ProcessFileBytes.Stat
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution

theorem frameAt {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a c : PlatformState} {k : Nat} {i : Fin 16} {o : StepObs}
    (hw : valid w) (hit : ProcessOutside.Stat.Raw w e sig i k a c o) :
    ProcessOutside.InodeTick k a c o := frame hw hit

end Kernel.Proofs.Direct.ProcessFileBytes.Stat

copy_replay Kernel.Proofs.FileBytesStat [
  Kernel.Proofs.Direct.ProcessOutside.Stat.Step =>
    Kernel.Proofs.Direct.ProcessOutside.InodeTick,
  Kernel.Proofs.Direct.ProcessOutside.Stat.frame =>
    Kernel.Proofs.Direct.ProcessFileBytes.Stat.frameAt,
  Kernel.Proofs.Direct.ProcessOutside.Stat.follow =>
    Kernel.Proofs.Direct.ProcessFileBytes.Stat.follow,
  Kernel.Proofs.Direct.ProcessOutside.Stat.front =>
    Kernel.Proofs.Direct.ProcessFileBytes.Stat.front
] in Kernel.Proofs.Direct.ProcessOutside.Stat.descriptor
  Kernel.Proofs.Direct.ProcessOutside.Stat.pathname

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.FileBytesStat.Kernel.Proofs.Direct.ProcessOutside.Stat (descriptor pathname)
set_option autoImplicit false
set_option maxHeartbeats 950000

theorem statRow (resume : ResumeAnswer) : NonWriteRow (fun r => r = 7 ∨ r = 8 ∨ r = 9) := by
  intro w e sig b j i n ip t ent call ok cov adj
  apply quietHandler (num := ProcessView.nr (traceWith e sig b) j) resume ent call rfl
    (by omega) cov adj
  rintro l h ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩
  have path : ∃ cost, 0 < cost ∧ Resume.PlanCost e sig ProcessOutside.InodeTick cost l h
      (SlotModel.FsRun.FamilyFiles.StatEnd w e sig b l h) := by
    rcases ok with file | name
    · rw [file] at hd
      exact descriptor ent.src call pre src hist fresh hd mt rd kc kp hm
    have pc : (view h).pc = 0x204250 := by
      rw [mt.pc,hd.pc]
      rcases name with small | big
      · rw [small]; rfl
      · rw [big]; rfl
    exact pathname ProcessOutside.resolvePrefix ent.src call pre src hist fresh hd mt pc rd kc hm
  obtain ⟨cost,pos,run⟩ := path
  refine ⟨cost,pos,run.weaken ?_⟩
  rintro r d ⟨en,nb⟩
  have rp := RunGuardCold.Fresh.finishAt ent.src call pre src hist rd kp dk fresh hd mt en
  exact ⟨ProcessOutside.Stat.wide ent call rp,nb⟩

end Kernel.Proofs.Direct.ProcessFileBytes
