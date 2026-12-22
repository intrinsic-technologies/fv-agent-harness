import Kernel.Proofs.ClockCall.History
import Kernel.Proofs.ProcessClockReceipt
import Kernel.Proofs.CheckedRefinement

namespace Kernel.Proofs.Direct.ClockCall
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessClock (ClockReceipt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j k l m p q : Nat} {i : Fin 16} {r : Addr}

theorem timestamp (sim : Refinement.Match e sig b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l) (lt : p < l)
    (stamp : ProcessView.Timestamp e (traceWith e sig b) p) :
    ProcessView.Timestamp e (Kernel.Spec.Execution.traceWith e sig b) p := by
  unfold ProcessView.Timestamp
  rw [sim.state (cov.mono (Nat.le_of_lt lt)),sim.state (cov.mono (Nat.succ_le_of_lt lt))]
  exact stamp

theorem observed (sim : Refinement.Match e sig b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (kj : k ≤ j) (jl : j < l) (ql : q ≤ l)
    (tree : UserState.Tree (traceWith e sig b j).cpu.external i)
    (ans : ClockReceipt e sig b j m q i (traceWith e sig b l).cpu.external r)
    (ax : (traceWith e sig b l).cpu.GPR[0] = r)
    (boot : r = 0 → m < k ∧ ProcessView.Timestamp e (traceWith e sig b) m) :
    ProcessView.ClockResult e (Kernel.Spec.Execution.traceWith e sig b) i k j l := by
  unfold ProcessView.ClockResult
  rw [sim.state cov,sim.state (cov.mono (Nat.le_of_lt jl)),ax]
  have cases : r = 0xffffffffffffffea ∨ r = 0xfffffffffffffff2 ∨
      r = 0 ∧ (regRdi (traceWith e sig b j).cpu).toNat ≤ 1 := by
    cases ans.result with
    | invalid => exact .inl rfl
    | fault => exact .inr (.inl rfl)
    | ok id => exact .inr (.inr ⟨rfl,id⟩)
  rcases cases with invalid | fault | ⟨ok,id⟩
  · obtain ⟨bad,frame⟩ := ans.invalid invalid
    exact .inl ⟨.inl ⟨bad,invalid⟩,ans.tables,ans.mappings tree,fun a h _ => frame a h⟩
  · obtain ⟨valid,_,frame⟩ := ans.fault fault
    exact .inl ⟨.inr ⟨valid,fault,ans.inaccessible tree fault⟩,
      ans.tables,ans.mappings tree,fun a h _ => frame a h⟩
  obtain ⟨early,initial⟩ := boot ok
  obtain ⟨_,t,lo,hi,event,priv,pc,data⟩ := ans.success ok
  have now : ProcessView.Timestamp e (traceWith e sig b) t :=
    ⟨priv,event.pc,pc,event.low,event.high⟩
  exact .inr ⟨id,ok,⟨ans.tables,ans.mappings tree,fun a h skip => ans.bytes a ⟨h,skip⟩⟩,
    m,early,t,by omega,by omega,timestamp sim cov (by omega) initial,
    timestamp sim cov (by omega) now,ans.bootWord ok,data⟩

end Kernel.Proofs.Direct.ClockCall
