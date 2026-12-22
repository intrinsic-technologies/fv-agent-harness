import Kernel.Proofs.ProcessSwitchReplied
import Kernel.Spec.Guarantees.ProcessView.Calls
import Kernel.Proofs.ProcessPipeCallCommit
import Kernel.Proofs.ProcessPipeCallAttribution
import Kernel.Proofs.VisitVectorReadEntry
import Kernel.Proofs.VisitReadFreshEntry
import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits Leaf Widen)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open RunGuardCold (AnswerReady ParkedCaller)
open RunGuardCold.Fresh (Tick HistKept kept_files Replied)
open Assembly.Slice (UserResources RetryNumber)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open ProcessPipeCall (countEq row)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k j l n t m : Nat} {i : Slot} {ip : Addr}
  {p : Rings.Pipe} {wr : Bool} {xs : List UInt8}

omit [Kernel.Proofs.NetworkConfig] in
theorem beforeCommit {P : Check} {R : Resume.Post}
    (plan : Resume.PlanCost e sig P m l a R)
    (keep : ∀ {d x y o}, P d x y o → Frame Registry.fileBytes x.cpu.external y.cpu.external)
    (actual : traceWith e sig b l = a) (cv : CoveredPrefix e sig b l)
    (le : l ≤ t) (change : Rings.count (traceWith e sig b) t p ≠ Rings.count (traceWith e sig b) (t+1) p) :
    ∃ d y, l + m ≤ d ∧ d ≤ t ∧ Span e sig P l a d y ∧ R d y := by
  have early {d y} (path : Span e sig P l a d y) : d ≤ t := by
    apply Nat.le_of_not_lt
    intro lt
    have fr := keep ((path.traced actual cv).2.2 t le lt)
    apply change
    rw [countEq,countEq]
    apply congrArg BitVec.toNat
    symm
    have addr := PrepCopy.Pipe.count_nat (row p)
    have := (row p).isLt
    refine fr.load (a := PrepCopy.Pipe.countAddr (row p)) (n := 32) ⟨by omega,by omega,?_⟩
    intro q lo hi
    exact .inr ⟨by omega,by omega⟩
  rcases plan.until (Nat.le_succ_of_le le) with ⟨d,y,path,lo,_,out⟩ | ⟨y,path⟩
  · exact ⟨d,y,lo,early path,path,out⟩
  exact (Nat.not_succ_le_self _ (early path)).elim

def Dispatched (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Slot) (ip : Addr) (l : Nat) (c : PlatformState) : Prop :=
  restricted w c.cpu.external ∧
  ∃ d a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) d a ∧
    AtDispatchEntry w e sig b j i ip d a ∧
    Span e sig (Registry.PC.Avoid.Step HistKept w e sig) d a l c ∧
    SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
    ∃ x y, SlotModel.SysTransition.Fresh i (view a) y ∧
      SlotModel.SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x ∧
      Matches x (view c)

end Kernel.Proofs.Direct.ProcessPipeVector
