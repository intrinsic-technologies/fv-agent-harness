import Kernel.Proofs.ProcessFileRegularLiveEditInsert
import Kernel.Proofs.ProcessFileRegularLiveEditLookup
import Kernel.Proofs.ProcessFileRegularLiveFrameStores
import Kernel.Proofs.ProcessFileRegularCountCreate

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Paths (nextInode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

theorem mkdirAtParents : AtResult Parents (MkdirAtWith MkdirParentTag) := by
  intro w e sig b j i n ip t c ent call stop old
  have dom := domainAtIssued ent call
  obtain ⟨_,_,_,_,h,arr,_,_,_,z,_,_,_,tagged,res,v,rel,ret⟩ := stop
  obtain ⟨_,_,_,src,_,_,_,_,_,_,_,_,fresh,hd,mt⟩ := arr
  have before : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external h.cpu.external :=
    (src.frame.mono fun _ hp => hp.1).trans (RunGuardCold.Fresh.toEntry fresh hd mt)
  have entry := Parents.replyFrame before old
  refine framedParents (m := v.ram) (rel.mem.mono fun _ hp => hp.input) ?_
  rcases ret with ⟨_,_,back⟩ | ⟨missing,failed | made⟩
  · rw [back.ram]
    exact framedParents (mkdirRecords res.frame) entry
  · obtain ⟨_,_,prep,back,_⟩ := failed
    rw [back.ram]
    exact framedParents (mkdirRecords prep.scratch) entry
  obtain ⟨s,p,x,q,prep,_,pos,hi,free,source,clear,copied,back⟩ := made
  rw [back.ram]
  have names := copied.frame hi
  have fr := mkdirRecords prep.scratch
  have prior := framedParents fr entry
  have counter : nextInode s ≠ 0 :=
    (domainFramed fr (Domain.replyFrame before dom)).next
  obtain ⟨assigned,_,_,linked⟩ := clear.fields hi names
  have effect := directoryMade pos hi free source clear names
  obtain ⟨d,atDir,tag⟩ := tagged missing (fr.mono fun _ hp => hp.records)
  have up := mkdirUp hi source clear names
  rw [parent_read] at up
  exact mkdirInserted prior effect (fun zero => counter (assigned.symm.trans zero))
    linked tag (mkdirLinked source atDir) (up.trans atDir.symm)

theorem mkdirParents (plan : LivePlan) (answer : AfterAnswer Parents) :
    CallRow Parents (fun nr => nr = 12) := by
  intro w e sig b j i n ip l ent call nr cov next old
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact denied Parents.replyFrame answer ent call (by rw [nr]; unfold CheckedNumber; decide)
      cap cov next old
  obtain ⟨t,le,_,stop⟩ := mkdirResultWith ent call nr cap (mkdirResolveParent plan)
    next.order (.inl next.user)
  exact scalar Parents.replyFrame answer ent call cov next le stop.1 stop.2.1 stop.2.2.1
    (mkdirAtParents ent call stop old)

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
