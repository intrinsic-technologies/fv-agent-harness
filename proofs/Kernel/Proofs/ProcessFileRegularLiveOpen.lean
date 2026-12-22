import Kernel.Proofs.ProcessFileRegularLiveOpenRollback
import Kernel.Proofs.ProcessFilesOpenEffectPreserve
import Kernel.Proofs.ProcessFileRegularDenial
import Kernel.Proofs.ProcessPathSemanticsPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open SlotModel.SysSeek (ReadByte)
open OpenResult
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

theorem openAtParents : AtResult Parents AtDomainReturn := by
  intro w e sig b j p n ip t c _ _ stop prior
  obtain ⟨_,_,_,_,arr,_,z,v,res,_,ret,vm⟩ := stop
  have start := arr.records.trans (resolveReads res)
  have last : Frame ReadByte v.ram c.cpu.external := vm.mem.mono fun _ hp => hp.input
  rcases ret with early | ⟨y,u,i,d,hs,_,hi,cause,out⟩
  · exact prior.read (start.trans ((early.ram.mono fun _ hp => readScratch hp).trans last))
  have before := prior.read (start.trans (splitReads hs))
  cases out with
  | full _ old ex =>
    obtain ⟨a,af,back⟩ := ex
    rcases cause with ⟨_,present⟩ | ⟨_,made⟩
    · rw [back.ram] at last
      have fr := fullReads hi af
      rw [present.tail.ram] at fr
      exact before.read (fr.trans last)
    rw [made.tail.created] at old
    exact absurd old (by decide)
  | ok _ success =>
    have ready : Parents u.ram := by
      rcases cause with ⟨_,present⟩ | ⟨_,made⟩
      · rw [present.tail.ram]
        exact before
      exact parentsAllocated before (allocated hs made)
    obtain ⟨rest,head,_⟩ := OpenResult.installed hi success vm
    refine parentsHeaders ready ?_
    intro k bound
    by_cases eq : i = k
    · exact eq ▸ head
    exact OpenResult.Header.ofFields (rest k bound eq)
  | undo _ created failed =>
    rcases cause with ⟨_,present⟩ | ⟨_,made⟩
    · exact (created (by rw [present.tail.created]; decide)).elim
    have init := allocated hs made
    exact (parentsUndo hi (allocatedNotDir init) failed (parentsAllocated before init)).read last

theorem openParents (answer : AfterAnswer Parents) : CallRow Parents (fun nr => nr = 4) :=
  openDomainRow ProcessPath.domainPlan (denied Parents.replyFrame answer)
    Parents.replyFrame answer openAtParents

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
