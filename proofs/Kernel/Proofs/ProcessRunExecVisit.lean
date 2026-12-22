import Kernel.Proofs.ProcessRunExecReply
import Kernel.Proofs.ProcessRunCallReads
import Kernel.Proofs.SysTransitionPidCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep ScheduledAnswer
  AnswerAt Origin GuardBytes)
open Direct.Schedule (procTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k l n : Nat}
  {b a d : PlatformState} {i : Fin 16} {ip : Addr} {s : TraceStates} {x y z : View}

theorem ExecAnswer.serviced (h : ExecAnswer i x y) (o : Origin s j i ip x) (mt : Matches y z) :
    AnswerAt s j i x 0xfffffffffffffff3 z := by
  refine ⟨⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],by rw [mt.regs,h.tf],?_⟩,
    h.words.transfer mt.mem,?_⟩
  · exact (mt.mem.load SysTransition.retInside).trans h.ret
  · exact o.guards.trans ((h.frame.mono fun _ hp => guard_outside_exec hp i).trans
      (mt.mem.mono fun _ hp => hp.input))

structure ExecVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (i : Fin 16) (ip : Addr) (l : Nat) (d : PlatformState) : Prop where
  issued : IssuedCall w e sig b j i n ip
  number : regRax (traceWith e sig b j).cpu = 23
  closed : field (traceWith e sig b j) i lm.procFsCapOff = 0
  length : j + 218 ≤ l
  covered : CoveredPrefix e sig b l
  state : traceWith e sig b l = d
  history : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d
  result : ScheduledAnswer w e (traceWith e sig b) j i 0xfffffffffffffff3 d
  conditions : UserRun.Conditions w sig l d
  frame : Frame (fun p => outsideExec i p ∧ Inputs p) (traceWith e sig b j).cpu.external d.cpu.external
  reads : ∀ t, Frame (UserState.Reads t) (traceWith e sig b (j+1)).cpu.external d.cpu.external

namespace ExecVisit
variable (v : ExecVisit w e sig b j n i ip l d)
include v

theorem current : ramReadU32 d.cpu.external lm.currentSlotAddr = i.val.toUInt32 :=
  (SysTransition.same_current v.result.answer.guards).trans v.issued.start.origin.current

theorem runnable : field d i lm.procStateOff = 1 :=
  (v.result.state i).trans v.issued.start.origin.runnable

end ExecVisit

end Kernel.Proofs.Direct.SlotModel.ProcessRun
