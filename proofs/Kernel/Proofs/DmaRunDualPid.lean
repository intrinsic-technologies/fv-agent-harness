import Kernel.Proofs.DmaRunDualRequest
import Kernel.Proofs.DmaRunDualRing
import Kernel.Proofs.DmaRunDualPick
import Kernel.Proofs.SlotModelHistoryCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessRun (Roles field lm)
open SlotModel.SysTransition (IssuedCall AnswerWords)
open SlotModel.SysTransition.History (Scheduled pid getpidPlan)
open SlotModel.Schedule (Parked NextSelection successor modeAddr)
open SlotModel.TrapLanding.Debug (Physical)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure PidReady (up : Bool) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) (n : Nat) (ip : Addr)
    (j : Nat) (y : PlatformState) : Prop where
  issued : IssuedCall w e sig b k i n ip
  device : Dual up e sig b j y
  path : ∃ l z, Span e sig (Physical w e sig) (k+1) (traceWith e sig b (k+1)) l z ∧
    Scheduled w e sig b k i ip l z 202 (pid (traceWith e sig b) k i) j y

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j n : Nat} {up : Bool} {i : Fin 16} {ip : Addr}

theorem Dual.getpid (a : Dual up e sig b k x) (p : Resume.Boundary (RunPrefix I) w e sig b k x)
    (src : UserRun.AtUser w sig k i x)
    (ret : UserRun.Retired w e sig k x i
      (UserRun.callResult (input e (raiseSignal (sig k) x)) n ip))
    (roles : Roles (traceWith e sig b) k) (run : field x i lm.procStateOff = 1)
    (cur : ramReadU32 x.cpu.external lm.currentSlotAddr = i.val.toUInt32)
    (nr : regRax x.cpu = 31) :
    RunSecurity.DeviceRule w e sig b k (raiseSignal (sig k) x) ∧
    ∃ cost, (cost = 203 ∨ cost = 216) ∧ Resume.PlanCost e sig (RunEdge w e sig) cost k x
      (PidReady up w e sig b k i n ip) := by
  obtain ⟨m,size,plan⟩ := a.toEntry p src ret roles run cur
  refine ⟨retiredDevice p.boot a.boundary src.ready.toSource ret,m+202,by omega,?_⟩
  apply plan.bind (m := 202)
  rintro l z ⟨call,entry,steps,start⟩
  have traceNr : regRax (traceWith e sig b k).cpu = 31 := by rw [p.atIndex,nr]
  have dispatch := getpidPlan entry p.boot.2.1 traceNr
  apply (dispatch.map (Q := RunEdge w e sig) fun _ _ _ _ _ hit => hit.runEdge).weaken
  intro j y out
  exact ⟨call,start.requested p.boot entry out.dispatch.path out.queued,l,z,steps,out⟩

end Kernel.Proofs.Direct.DmaRun
