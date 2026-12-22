import Kernel.Proofs.ProcessFileRegularCountExec
import Kernel.Proofs.ProcessFileRegularCountReplies
import Kernel.Proofs.ProcessFileRegularCountReads
import Kernel.Proofs.ProcessFileRegularCountWrites
import Kernel.Proofs.ProcessFileRegularCountDevices
import Kernel.Proofs.ProcessFileRegularCountVm
import Kernel.Proofs.ProcessFileRegularCountDup
import Kernel.Proofs.ProcessFileRegularCountSeek
import Kernel.Proofs.ProcessFileRegularCountRename
import Kernel.Proofs.ProcessFileRegularVisits
import Kernel.Proofs.ProcessFileRegularRows
import Kernel.Proofs.ProcessFileBlocksPark
import Kernel.Proofs.ProcessOutScheduleProof

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessOutside.ScheduleProof
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

private theorem blockBoth (park : AfterPark both) : BlockedRow both := by
  intro w e sig b j i n ip l t ent call cov next le rp eligible bl long old
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have p := rp.blocked (cost := 1) ent.here ent.src chk call (by decide) long eligible bl
  exact parkReady storeBoth park ent p cov next (by omega) le old

private theorem callsBoth (run : Continuations both)
    (opened : CallRow both (fun nr => nr = 4)) : CallRow both (fun _ => True) := by
  have deny : DenialRow both := denied replyBoth run.answer
  have save : ScalarRow both := scalar replyBoth run.answer
  have block : BlockedRow both := blockBoth run.park
  intro w e sig b j i n ip l ent call _ cov next old
  let nr := (regRax (traceWith e sig b j).cpu).toNat
  by_cases high : 37 ≤ nr
  · exact unknownSaved replyBoth run.answer ent call high cov next old
  have cases37 : ∀ r : Fin 37,
      (r.val ∈ [7,8,9,12,13,14,16,17,21,22,27,29,31] ∨ (r.val = 34 ∨ r.val = 35) ∨ r.val = 36) ∨
      r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨
      (r.val = 5 ∨ r.val = 28) ∨ r.val = 6 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 15 ∨
      (r.val = 18 ∨ r.val = 19 ∨ r.val = 20) ∨ r.val = 23 ∨ r.val = 24 ∨
      r.val = 25 ∨ r.val = 26 ∨ r.val = 30 ∨ r.val = 32 ∨ r.val = 33 := by decide +kernel
  rcases cases37 ⟨nr,by omega⟩ with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact savedCalls run.answer ent call h cov next old
  · exact readRow save block readBothAt ent call h cov next old
  · exact writeBoth save block ent call h cov next old
  · exact readvBoth save block ent call h cov next old
  · exact writevBoth save block ent call h cov next old
  · exact opened ent call h cov next old
  · exact closeCalls run.answer ent call h cov next old
  · exact seekRow replyBoth run.answer seekBoth ent call h cov next old
  · exact chmodRowOf deny save chmodBoth ent call h cov next old
  · exact listRow deny save listBoth ent call h cov next old
  · exact renameRow ProcessPath.plan deny save renameBoth ent call h cov next old
  · exact vmBoth run.answer ent call h cov next old
  · exact execBoth run ent call h cov next old
  · exact waitBoth run.answer run.park ent call h cov next old
  · exact exitGroupBoth run.exit ent call h cov next old
  · exact killBoth run.answer ent call h cov next old
  · exact pollBoth run.answer run.park ent call h cov next old
  · exact clockBoth save ent call h cov next old
  exact randomBoth save ent call h cov next old

theorem occupiedWith (choice : ChoiceCutOf (Carries both) UserTarget)
    (opened : AfterAnswer both → CallRow both (fun nr => nr = 4)) : AtUser Occupied := by
  have run : Continuations both := continuations
    (scheduleOf rulesBoth retryReadBoth retryWriteBoth retryReadvBoth retryWritevBoth
      retryWaitBoth retryPollBoth choice)
  have all : AtUser both := atUser firstBoth readBoth
    (callsBoth run (opened run.answer)) (trapsBoth run.fault)
  apply occupiedOf
  intro w e sig b j hb cov user
  exact (all hb cov user).1

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
