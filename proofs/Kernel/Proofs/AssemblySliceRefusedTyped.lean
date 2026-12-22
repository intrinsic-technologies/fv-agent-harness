import Kernel.Proofs.AssemblySliceRefusedQuiet

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

theorem pidAnswer {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n m : Nat} {i : Fin 16} {ip r : Addr}
    (h : IssuedCall w e sig b j i n ip)
    (ans : ∀ {k a}, AtDispatchEntry w e sig b j i ip k a →
      Resume.PlanCost e sig (Step w e sig) m k a (Scheduled w e sig b j i ip k a m r)) :
    ∃ cost, (cost = m ∨ cost = m+13) ∧
      Resume.PlanCost e sig (PidStep w e sig) cost (j+1) (traceWith e sig b (j+1))
        (fun l d => Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d ∧
          j+1+cost ≤ l ∧ ∃ k a, Scheduled w e sig b j i ip k a m r l d) := by
  obtain ⟨c,sz,entry⟩ := h.entryControl
  refine ⟨c+m,by omega,?_⟩
  apply ((entry.map (Q := PidStep w e sig) fun _ _ _ _ _ s => .inl s).history).bind
  rintro k a ⟨path,lo,ent⟩
  apply ((ans ent).map (Q := PidStep w e sig) fun _ _ _ _ _ s => .inr s).history.weaken
  rintro l d ⟨tail,hi,out⟩
  exact ⟨path.trans tail,by omega,k,a,out⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.History

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

open Assembly (Here)
open Assembly.Slice (LaterUser Refused)
open SlotModel.SysTransition (IssuedCall PidStep)
open SlotModel.SysTransition.History (Scheduled)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}

theorem refusedTyped
    (call : IssuedCall w e sig b j i n ip)
    (h : Refused (regRax (traceWith e sig b j).cpu).toNat (traceWith e sig b) j) :
    ∃ r m cost, 0 < cost ∧
      Resume.PlanCost e sig (PidStep w e sig) cost (j+1) (traceWith e sig b (j+1))
        (fun l d => Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d ∧
          j+1+cost ≤ l ∧ ∃ k a, Scheduled w e sig b j i ip k a m r l d) := by
  rcases h with nr | ⟨raw, other⟩
  · obtain ⟨cost,sz,plan⟩ := SlotModel.SysTransition.History.pidAnswer call
      fun ent => SlotModel.SysTransition.History.unknownLogged ent call.env nr
    exact ⟨_,_,cost,by omega,plan⟩
  · have raw' := Kernel.Proofs.Direct.SlotModel.SysTransition.ServiceNumber.of_toNat raw
    obtain ⟨cost,sz,plan⟩ := SlotModel.SysTransition.History.pidAnswer call
      fun ent => SlotModel.SysTransition.History.rawDeniedLogged ent call.env other raw'
    exact ⟨_,_,cost,by omega,plan⟩

end Kernel.Proofs.Direct.RunGuardCold
