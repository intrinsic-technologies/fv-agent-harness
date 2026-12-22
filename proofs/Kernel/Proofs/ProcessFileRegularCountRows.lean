import Kernel.Proofs.ProcessFileRegularCountChdir
import Kernel.Proofs.ProcessFileRegularCountCreate
import Kernel.Proofs.ProcessFileRegularCountUnlink
import Kernel.Proofs.ProcessFileRegularCountForkAt
import Kernel.Proofs.ProcessFileRegularCountPipe
import Kernel.Proofs.ProcessFileRegularQuiet
import Kernel.Proofs.ProcessFileRegularQueries
import Kernel.Proofs.ProcessFileRegularFcntlTables
import Kernel.Proofs.ProcessFileBlocksNetwork
import Kernel.Proofs.ProcessFilesRemoveRow

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysTransition (OutsideCall)
open RunGuardCold.SysArch (tableKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem callBoth {i : Fin 16} {m n : Ram}
    (fr : Frame (fun p => FsRun.Records p ∧ OutsideCall i p) m n) (old : both m) : both n :=
  ⟨keepCall fr old.1,throughMeta (fr.mono fun _ h => ⟨FsRun.TableBytes.records (.inl h),
    (SlotModel.SysSeek.onReads i (.inl (.inl h))).2⟩) old.2⟩

variable [Kernel.Proofs.NetworkConfig]

private theorem archBoth (answer : AfterAnswer both) : CallRow both (fun nr => nr = 21) := by
  refine archSaved replyBoth ?_ answer
  intro i m n fr old
  exact ⟨archFrame fr old.1,throughMeta ((tableKeep fr).mono fun _ hp => .inl hp) old.2⟩

private theorem fcntlBoth (answer : AfterAnswer both) : CallRow both (fun nr => nr = 29) := by
  refine fcntlSaved replyBoth ?_ answer
  intro p u v act bal upd old
  refine ⟨fcntlUpdate bal upd old.1,?_⟩
  intro o high free
  refine viaPrefix o (upd.above.mono ?_) old.2 high free
  intro q hit
  have := inodeAddr_bounds o.isLt
  unfold prefixBytes Window at hit
  exact ⟨by omega,by omega⟩

theorem savedCalls (answer : AfterAnswer both) :
    CallRow both (fun nr => nr ∈ [7,8,9,12,13,14,16,17,21,22,27,29,31] ∨ (nr = 34 ∨ nr = 35) ∨ nr = 36) := by
  have save : ScalarRow both := scalar replyBoth answer
  have deny : DenialRow both := denied replyBoth answer
  have stat : AtResult both StatStop := statSaved readBoth replyBoth
  intro w e sig b j i n ip l ent call which cov next old
  rcases which with choices | net
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact fstatSaved readBoth replyBoth callBoth answer save ent call h cov next old
    · exact statRow deny save stat ent call h cov next old
    · exact lstatSaved replyBoth answer save stat ent call h cov next old
    · exact mkdirBoth answer ent call h cov next old
    · exact rmdirBoth answer ent call h cov next old
    · exact removeRow ProcessPath.plan deny save removeBoth ent call h cov next old
    · exact chdirBoth answer ent call h cov next old
    · exact getcwdSaved readBoth replyBoth save ent call h cov next old
    · exact archBoth answer ent call h cov next old
    · exact forkBoth answer ent call h cov next old
    · exact pipeBoth answer ent call h cov next old
    · exact fcntlBoth answer ent call h cov next old
    · exact getpidSaved replyBoth answer ent call h cov next old
  exact serviceAccount callBoth answer ent call net cov next old

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
