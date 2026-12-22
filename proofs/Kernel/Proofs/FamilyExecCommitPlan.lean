import Kernel.Proofs.FamilyExecCommitFresh

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (StrongTick ExecFreshReady ExitedStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d : PlatformState} {k j n t : Nat} {ip : Addr} {o : StepObs}

def ExecCommitTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) : Check := fun k c d o =>
  ExecMappedTick w e sig b i k c d o ∨ ExecRestoreTick i w e sig k c d o

theorem ExecCommitTick.strong (h : ExecCommitTick w e sig b i k c d o)
    (edge : Edge e sig k c d o) : StrongTick w e sig b k c d o :=
  h.elim ExecMappedTick.strong fun s => ExecRestoreTick.strong s edge b

theorem ExecMapped.freshPlan (v : ExecMapped w e sig b i j a n t d)
    (cut : CommitEntry w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecRestoreTick i w e sig) cost t d
      (ExecFreshVisit w e sig b k i) := by
  obtain ⟨cost,pos,path⟩ := v.stackPlan cut
  have first := path.map (Q := ExecRestoreTick i w e sig) fun _ _ _ _ _ s => .inl s
  exact ⟨cost + execFreshCost,by omega,first.bind fun vec => vec.freshPlan cut words⟩

theorem commitRaw (cut : CommitEntry w e sig b k i ip j a) (other : i ≠ 0)
    (inode : ∃ n, ExecPre.InodeSource a.cpu.external n ∧ n ≠ 2)
    (reply : memLoad a.cpu.external 0x123fee8 64 = Direct.Schedule.stackTF ∧
      memLoad a.cpu.external 0x123ff08 64 = Kernel.Proofs.Direct.SlotModel.Schedule.stride i ∧
      memLoad a.cpu.external 0x123ff48 64 = 0x2070b2) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecCommitTick w e sig b i) cost j a
      (fun l f => ExecFreshVisit w e sig b k i l f ∨ ExitedStop w e sig b k i l f) := by
  obtain ⟨n,src,ordinary⟩ := inode
  have words := cut.replyWords reply
  obtain ⟨cost,pos,mapped⟩ := cut.mappedPlan other src ordinary words
  have entry := mapped.map (Q := ExecCommitTick w e sig b i) fun _ _ _ _ _ s => .inl s
  obtain ⟨r,plan⟩ := RunGuardCold.Cost.bindVariable entry
    (S := fun l f => ExecFreshVisit w e sig b k i l f ∨ ExitedStop w e sig b k i l f) fun post => by
      rcases post with v | ex
      · obtain ⟨m,_,tail⟩ := v.freshPlan cut words
        exact ⟨m,(tail.map (Q := ExecCommitTick w e sig b i)
          fun _ _ _ _ _ s => .inr s).weaken fun fresh => .inl fresh⟩
      · exact ⟨0,.here (.inr ex)⟩
  exact ⟨cost + r,by omega,plan⟩

theorem commitPlan (cut : CommitEntry w e sig b k i ip j a) (other : i ≠ 0)
    (inode : ∃ n, ExecPre.InodeSource a.cpu.external n ∧ n ≠ 2)
    (reply : memLoad a.cpu.external 0x123fee8 64 = Direct.Schedule.stackTF ∧
      memLoad a.cpu.external 0x123ff08 64 = Kernel.Proofs.Direct.SlotModel.Schedule.stride i ∧
      memLoad a.cpu.external 0x123ff48 64 = 0x2070b2) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (StrongTick w e sig b) cost j a
      (fun l f => ExecFreshReady w e sig b i l f ∨ ExitedStop w e sig b k i l f) := by
  obtain ⟨cost,pos,path⟩ := commitRaw cut other inode reply
  exact ⟨cost,pos,(path.map (Q := StrongTick w e sig b)
    fun _ _ _ _ edge h => ExecCommitTick.strong h edge).weaken
      fun result => result.imp_left ExecFreshVisit.toExecFreshReady⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
