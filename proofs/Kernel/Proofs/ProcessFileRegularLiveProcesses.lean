import Kernel.Proofs.ProcessFileRegularParentExec
import Kernel.Proofs.ProcessFileBlocksFault
import Kernel.Proofs.ProcessFileBlocksExit
import Kernel.Proofs.ProcessFileBlocksForkRow
import Kernel.Proofs.ProcessFileBlocksKill
import Kernel.Proofs.ProcessFileBlocksPoll
import Kernel.Proofs.ProcessFilesDomainWait

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem parentFaults (fault : AfterFault Parents) : TrapRow Parents :=
  Regular.faultRow (P := Parents) readParents (fun old ha done => old.exit ha done) fault

theorem processParents (run : Continuations Parents) :
    CallRow Parents (fun nr => nr ∈ [22,23,24,25,26,30]) := by
  have fork : CallRow Parents (fun nr => nr = 22) := by
    intro w e sig b j i n ip l ent call nr cov next prior
    refine Regular.forkRow (P := Parents) (fun fr old => old.metadata fr) ?_
      run.answer ent call nr cov next prior
    intro r v small old
    exact old.store small _ (SlotModel.ProcessRun.openRefs_addr small)
      (by decide) (.inr (.inl (by decide)))
  intro w e sig b j i n ip l ent call which cov next old
  simp only [List.mem_cons,List.not_mem_nil,or_false] at which
  rcases which with h | h | h | h | h | h
  · exact fork ent call h cov next old
  · exact execParents run ent call h cov next old
  · exact Regular.waitRow (P := Parents) readParents Parents.replyFrame Parents.wakeFrame
      run.answer run.park ent call h cov next old
  · exact Regular.exitRow (P := Parents) readParents (fun prev ha done => prev.exit ha done)
      run.exit ent call h cov next old
  · exact Regular.killRow (P := Parents) readParents (fun prev ha done => prev.exit ha done)
      run.answer ent call h cov next old
  exact Regular.pollRow (P := Parents) readParents Parents.replyFrame Parents.wakeFrame
    run.answer run.park ent call h cov next old

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
