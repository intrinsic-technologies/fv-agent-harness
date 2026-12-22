import Kernel.Proofs.SlotModelHistoryPlan
import Kernel.Proofs.SlotModelHistoryGetpid
import Kernel.Proofs.SlotModelInterval
import Kernel.Proofs.SysTransitionQueued
import Kernel.Proofs.RunServiceManaged

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.Schedule (procTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {h j k l n t : Nat} {a b c : PlatformState} {i : Fin 16} {ip r : Addr}
  {owner : FsRun.Owners}

theorem Step.conditions (path : Span e sig (Step w e sig) k a l c)
    (old : UserRun.Conditions w sig k a) (ready : Ready w e c) (kernel : KernelState c) :
    UserRun.Conditions w sig l c := by
  have steps := RequestStep.path (Step.path path)
  refine ⟨⟨ready.present,ready.precise⟩,⟨?_,?_,?_⟩,old.prior.block steps,
    (UserRun.TableFrame.block steps).gdt old.gdt⟩
  · rw [kernel.ss]; rfl
  · rw [kernel.ss]; rfl
  · rw [Step.mxcsrEq path]; exact old.mxcsr

structure Scheduled (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr)
    (k : Nat) (a : PlatformState) (n : Nat) (r : Addr) (l : Nat) (c : PlatformState) : Prop where
  entry : AtDispatchEntry w e sig b j i ip k a
  path : Span e sig (Step w e sig) k a l c
  length : k + n ≤ l
  queued : Queued w e (traceWith e sig b) j i r c
  dispatch : DispatchPrefix w e sig b j i ip k a l c
  conditions : UserRun.Conditions w sig l c
  kept : Kept a c
  data : DataKept a c
  frame : CallFrame i a.cpu.external c.cpu.external

theorem answerPlan (src : AtDispatchEntry w e sig b j i ip k a)
    (he : EnvValid c6iMetalLayout e) (cert : Safe.Proof n (view a) (Answer i (view a) r)) :
    Resume.PlanCost e sig (Step w e sig) n k a (Scheduled w e sig b j i ip k a n r) := by
  apply (follow (sig := sig) (k := k) he src.selected cert (.refl _)).history.weaken
  rintro l c ⟨path,len,sel,keep,data,y,q,mt⟩
  have atSched := q.atSchedule src.origin mt
  have ans : ScheduledAnswer w e (traceWith e sig b) j i r c := by
    refine ⟨sel,data.ordinary src.data,atSched.toAtSchedule,?_,atSched.guards⟩
    intro index hi
    have word := atSched.words index hi
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from src.regs] at word
    exact word
  have fr : CallFrame i a.cpu.external c.cpu.external :=
    fun p hp => (mt.mem p hp.2).trans (q.frame p hp.1)
  have dispatch := src.prefixOf (Step.path path)
  have queued : Queued w e (traceWith e sig b) j i r c :=
    ⟨ans,fun p hp => fr.fromInputs src.frame p ⟨hp.2,hp.1⟩,
      (ans.state i).trans src.origin.runnable,dispatch.current⟩
  exact ⟨src,path,len,queued,dispatch,Step.conditions path src.conditions sel.ready sel.kernel,
    keep,data,fr⟩

theorem getpidPlan (src : AtDispatchEntry w e sig b j i ip k a)
    (he : EnvValid c6iMetalLayout e) (nr : regRax (traceWith e sig b j).cpu = 31) :
    Resume.PlanCost e sig (Step w e sig) 202 k a
      (Scheduled w e sig b j i ip k a 202 (pid (traceWith e sig b) j i)) :=
  answerPlan src he (getpidAnswer src.origin nr)

namespace Scheduled
variable (out : Scheduled w e sig b j i ip k a n r l c)
include out

theorem saved : WordAt c.cpu.external (procTF i + 112) r := out.queued.answer.words.result

theorem roles (old : Roles (traceWith e sig b) k) : Roles (traceWith e sig b) l :=
  Step.roles out.path out.entry.state out.entry.covered old

theorem channels (old : Roles (traceWith e sig b) k)
    (ch : FsRun.Channels (traceWith e sig b) k owner) :
    FsRun.Channels (traceWith e sig b) l owner := by
  have le := out.entry.passage.fold (fun t _ => j ≤ t) (Nat.le_succ _)
    fun _ _ _ _ prev _ _ => Nat.le.step prev
  exact (Step.channels out.path out.entry.state out.entry.covered
    ⟨j,le,out.entry.origin.entered.1⟩ old ch).2

end Scheduled

end Kernel.Proofs.Direct.SlotModel.SysTransition.History
