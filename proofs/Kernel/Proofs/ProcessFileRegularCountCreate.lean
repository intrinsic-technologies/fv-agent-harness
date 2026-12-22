import Kernel.Proofs.ProcessFileRegularCountMode
import Kernel.Proofs.ProcessFileRegularCountMkdir
import Kernel.Proofs.ProcessFilesMkdirTables
import Kernel.Proofs.ProcessFilesDomainComplete

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.Paths (nextInode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem domainAtIssued {w e sig b j i n ip}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i) (call : IssuedCall w e sig b j i n ip) :
    Domain (traceWith e sig b j).cpu.external := by
  have hb := ent.start.boot
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  have cov := sim.covered.mpr call.covered
  have pre := cov.mono (Nat.le_succ j)
  have entered : ProcessView.Call pin (Kernel.Spec.Execution.traceWith e sig b) i j := by
    unfold ProcessView.Call Transport.entered
    rw [sim.state pre,sim.state cov]
    exact call.start.origin.entered
  rw [← sim.state pre]
  exact domainAtCall hb cov entered

theorem createdBoth : AtResult both MkdirAt := by
  intro w e sig b j i n ip t c ent call stop old
  have dom := domainAtIssued ent call
  obtain ⟨_,_,_,_,h,arr,_,_,_,_,_,_,_,res,v,rel,ret⟩ := stop
  obtain ⟨_,_,_,src,_,_,_,_,_,_,_,_,fresh,hd,mt⟩ := arr
  have before : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external h.cpu.external :=
    (src.frame.mono fun _ hp => hp.1).trans (RunGuardCold.Fresh.toEntry fresh hd mt)
  have entry := replyBoth before old
  refine readBoth (m := v.ram) (rel.mem.mono fun _ hp => hp.input) ?_
  rcases ret with ⟨_,_,back⟩ | ⟨_,failed | made⟩
  · rw [back.ram]
    exact readBoth (mkdirRecords res.frame) entry
  · obtain ⟨_,_,prep,back,_⟩ := failed
    rw [back.ram]
    exact readBoth (mkdirRecords prep.scratch) entry
  obtain ⟨s,p,x,q,prep,_,pos,hi,free,source,clear,copied,back⟩ := made
  rw [back.ram]
  have names := copied.frame hi
  have fr := mkdirRecords prep.scratch
  have prior := readBoth fr entry
  have counter : nextInode s ≠ 0 :=
    (domainFramed fr (Domain.replyFrame before dom)).next
  have assigned : inoId q p ≠ 0 := by
    rw [(clear.fields hi names).1]
    exact counter
  have effect := directoryMade pos hi free source clear names
  refine ⟨createdEmpty pos hi free effect.other (mkdirNoRefs hi clear names) prior.1,?_⟩
  intro u high empty
  by_cases eq : u.val = p
  · rw [eq] at empty
    exact (assigned empty).elim
  have same := effect.keep u.isLt eq
  have modeEq : inoMode s u.val = inoMode q u.val := same 16 32 (by decide)
  rw [← modeEq]
  exact prior.2 u high (same.id.trans empty)

theorem mkdirBoth (resume : AfterAnswer both) : CallRow both (fun nr => nr = 12) :=
  mkdirRow (denied replyBoth resume) (scalar replyBoth resume) createdBoth

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
