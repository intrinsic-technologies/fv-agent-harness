import Kernel.Proofs.DmaRunDual
import Kernel.Proofs.RunServiceDebug
import Kernel.Proofs.SlotModelCounter
import Kernel.Proofs.SysTransitionRejectRun
import Kernel.Proofs.SlotModelRequest
import Kernel.Proofs.SysTransitionService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun.Dual
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessRun (Roles field lm)
open SlotModel.SysTransition (IssuedCall issuedCall userIssue DispatchStep AtDispatchEntry Queued
  CallFrame RequestStep)
open SlotModel.TrapLanding.Debug (Physical)
open RunService (Managed Unused)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j l n : Nat} {up : Bool} {i : Fin 16} {ip r : Addr}

theorem physical (a : Dual up e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k) (path : Span e sig (Physical w e sig) k x j y) :
    Dual up e sig b j y := by
  cases up
  · exact Unused.through a hb path fun s => DispatchStep.quiet (.inl s)
  · exact Managed.physical a hb cov path

theorem toEntry (a : Dual up e sig b k x) (p : Resume.Boundary (RunPrefix I) w e sig b k x)
    (src : UserRun.AtUser w sig k i x)
    (ret : UserRun.Retired w e sig k x i
      (UserRun.callResult (input e (raiseSignal (sig k) x)) n ip))
    (roles : Roles (traceWith e sig b) k) (run : field x i lm.procStateOff = 1)
    (cur : ramReadU32 x.cpu.external lm.currentSlotAddr = i.val.toUInt32) :
    ∃ cost, (cost = 1 ∨ cost = 14) ∧ Resume.PlanCost e sig (RunEdge w e sig) cost k x (fun j y =>
      IssuedCall w e sig b k i n ip ∧ AtDispatchEntry w e sig b k i ip j y ∧
      Span e sig (Physical w e sig) (k+1) (traceWith e sig b (k+1)) j y ∧
      Dual up e sig b j y) := by
  have call := issuedCall p src ret roles run cur
  obtain ⟨m,size,plan⟩ := call.entry
  have start := a.retire p.boot ret
  rw [← (Edge.actual ret.step.retire p.atIndex p.covered).2.1] at start
  refine ⟨1+m,by omega,?_⟩
  apply (userIssue p src ret).bind
  rintro _ _ ⟨rfl,rfl⟩
  apply (plan.history.map (Q := RunEdge w e sig) fun _ _ _ _ _ s => s.run).weaken
  rintro j y ⟨path,_,entry⟩
  exact ⟨call,entry,path,start.physical p.boot call.covered path⟩

theorem requested (a : Dual up e sig b k x) (hb : Booted pin w e b)
    (entry : AtDispatchEntry w e sig b j i ip k x)
    (path : Span e sig (RequestStep w e sig) k x l y)
    (out : Queued w e (traceWith e sig b) j i r y) : Dual up e sig b l y := by
  have fr : CallFrame i x.cpu.external y.cpu.external := fun p hp =>
    (out.frame p ⟨hp.2,hp.1⟩).trans (entry.frame p hp.2).symm
  cases up
  · exact Unused.through a hb path fun s => s.kernel.live.quiet.2.2
  · exact Managed.kernel a hb entry.covered (RequestStep.path path) fr.counters
      fun down => fr.flag.trans down

end Kernel.Proofs.Direct.DmaRun.Dual
