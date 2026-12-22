import Kernel.Proofs.ProcessFileRegularScheduler
import Kernel.Proofs.ProcessFilesDomainDup
import Kernel.Proofs.ProcessFileRegularLiveReleaseClose
import Kernel.Proofs.ProcessFileRegularClose
import Kernel.Proofs.ProcessFileRegularSeek
import Kernel.Proofs.ProcessFileRegularDup
import Kernel.Proofs.ProcessFileRegularScalar
import Kernel.Proofs.ProcessFileBlocksNumbers
import Kernel.Proofs.ProcessFileBlocksArch
import Kernel.Proofs.ProcessFileBlocksDevices
import Kernel.Proofs.ProcessFileBlocksQueries
import Kernel.Proofs.ProcessFileBlocksGetcwd
import Kernel.Proofs.ProcessFileBlocksFstat
import Kernel.Proofs.ProcessFileBlocksVm
import Kernel.Proofs.ProcessFileBlocksPipeRow
import Kernel.Proofs.ProcessFileBlocksNetwork

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Checked.Execution
open SlotModel.SysSeek (onReads choose ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

theorem seekAtParents : AtResult Parents SeekAt := by
  intro w e sig b j i n ip t c _ _ ans old
  obtain ⟨_,_,_,src,_,_,x,_,_,start,_,_,_,_,_,_,_,_,_,_,ret,vm⟩ := ans
  have pre : Frame ReadByte (traceWith e sig b j).cpu.external x.ram :=
    (src.frame.mono fun _ hp => ReadByte.input hp).trans
      (start.frame.mono fun _ hp => onReads i hp)
  let q := choose x.ram i x.regs[6] x.regs[2] x.regs[1]
  have body : Frame FsRun.Metadata (q.update x.ram) c.cpu.external := by
    refine (ret.frame.mono ?_).trans
      (vm.mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records (.inl hp)))
    exact fun _ hp => SlotModel.SysRead.Secure.dispatch_records (FsRun.TableBytes.records (.inl hp))
  exact ((old.read pre).metadata ((q.fields x.ram).mono fun _ hp => .inl hp)).metadata body

theorem simpleParents (run : Continuations Parents) :
    CallRow Parents (fun nr => nr ∈ [5,6,7,9,17,18,19,20,21,27,28,29,31,32,33,34,35,36] ∨
      37 ≤ nr) := by
  have keep : ∀ {m n}, Frame FsRun.Metadata m n → Parents m → Parents n :=
    fun fr old => old.metadata fr
  have reply : ScalarRow Parents := scalar Parents.replyFrame run.answer
  intro w e sig b j i n ip l ent call which cov next old
  rcases which with numbers | high
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at numbers
    rcases numbers with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact closeRow Parents.replyFrame run.answer Parents.closeAt ent call h cov next old
    · exact seekRow Parents.replyFrame run.answer seekAtParents ent call h cov next old
    · exact fstatRow readParents run.answer reply ent call h cov next old
    · exact lstatRow keep run.answer reply ent call h cov next old
    · exact getcwdRow readParents reply ent call h cov next old
    · exact vmRow readParents run.answer ent call (.inl h) cov next old
    · exact vmRow readParents run.answer ent call (.inr (.inl h)) cov next old
    · exact vmRow readParents run.answer ent call (.inr (.inr h)) cov next old
    · exact archRow keep run.answer ent call h cov next old
    · exact pipe2Metadata keep run.answer ent call h cov next old
    · exact dupRow Parents.replyFrame run.answer Parents.dupAt ent call h cov next old
    · exact fcntlRow keep run.answer ent call h cov next old
    · exact getpidRow keep run.answer ent call h cov next old
    · exact clockRow readParents reply ent call h cov next old
    · exact randomRow readParents reply ent call h cov next old
    · exact serviceRows readParents run.answer ent call (.inl (.inl h)) cov next old
    · exact serviceRows readParents run.answer ent call (.inl (.inr h)) cov next old
    exact serviceRows readParents run.answer ent call (.inr h) cov next old
  exact unknownRow keep run.answer ent call high cov next old

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
