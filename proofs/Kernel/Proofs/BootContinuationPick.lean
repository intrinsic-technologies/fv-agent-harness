import Kernel.Proofs.ScheduleRunNext
import Kernel.Proofs.BootContinuationIretVisit
import Kernel.Proofs.TrapLandingPriority
import Kernel.Proofs.UserRunOrigin
import Kernel.Proofs.SysTransitionQueued
import Kernel.Proofs.BootContinuationSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessRun SlotModel.SysTransition
open Kernel.Proofs.Direct.Schedule (procTF)
open Kernel.Proofs.Direct.SlotModel.Schedule (HeldBytes held_answer successor NextSelection)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {s : GrubBoot.State} {source e : PlatformEnv}
  {start model b c : PlatformState} {sig : SignalSchedule} {j k l n cut : Nat}
  {ip : Addr} {i : Fin 16}

theorem Through.pid (pre : Through w s source e start model sig l) (le : j ≤ l) (i : Fin 16) :
    field (traceWith source sig start j) i 692 = field (traceWith e sig model j) i 692 := by
  have fr := (pre.context j le).rel.matches.mem
  exact role_eq (off := 692) (fr.mono fun _ hp => .inl (role_workspace hp)) i (by decide) (by decide)

theorem Through.getpidHeld (pre : Through w s source e start model sig l)
    (le : j+1 ≤ l) (nr : regRax (traceWith e sig model j).cpu = 31)
    (call : UserRun.Issued w e sig model j (traceWith e sig model j) i n ip
      (traceWith e sig model (j+1)))
    (post : Queued w e (traceWith e sig model) j i
      ((field (traceWith e sig model j) i 692).toBitVec.setWidth 64) b)
    (held : Frame (HeldBytes i) b.cpu.external (traceWith e sig model l).cpu.external) :
    let user := traceWith source sig start j
    let m := (traceWith source sig start l).cpu.external
    regRax user.cpu = 31 ∧ procWord i m 17 = ip ∧
      procWord i m 19 = SysTransition.fetchedFlags user.cpu.RFLAGS ∧
      procWord i m 20 = regRsp user.cpu ∧
      memLoad m (procTF i + 112) 64 = (field user i 692).toBitVec.setWidth 64 := by
  have lo : j ≤ l := Nat.le_trans (Nat.le_succ j) le
  have same := (pre.context j lo).rel
  have regs : (traceWith source sig start j).cpu.GPR =
      (traceWith e sig model j).cpu.GPR := same.matches.regs
  have flags : (traceWith source sig start j).cpu.RFLAGS =
      (traceWith e sig model j).cpu.RFLAGS := same.matches.flags
  have words := (held_answer held post.answer.words).transfer
    (pre.context l (Nat.le_refl _)).rel.matches.mem
  obtain ⟨pc,fl,sp,ax⟩ := words.user (traceWith e sig model j).cpu (ip := ip) call.regs
  refine ⟨?_,pc,?_,?_,?_⟩
  · unfold regRax
    rw [regs]
    exact nr
  · rw [flags]
    exact fl
  · unfold regRsp
    rw [regs]
    exact sp
  · rw [pre.pid lo i]
    exact ax

end Kernel.Proofs.Direct.BootPair
