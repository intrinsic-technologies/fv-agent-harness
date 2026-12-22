import Kernel.Proofs.VisitDupFilePlan
import Kernel.Proofs.VisitDescriptorDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {j n : Nat}

theorem dup2Typed (p : Assembly.Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 28) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (VisitTick w e sig) cost (j+1)
      (traceWith e sig b (j+1)) (VisitStop w e sig b j n i ip) := by
  obtain ⟨c0,_,first⟩ := VisitDescriptor.descPrefix call (.inr (.inl nr))
  have routed := first.map (Q := VisitTick w e sig) fun _ _ _ _ _ h =>
    ⟨.inl (Or.elim h (fun enter => .inl enter.1.1) (fun step => .inr step.1.1.1)),.inl h⟩
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable routed
    (S := VisitStop w e sig b j n i ip) (by
      rintro l c ⟨k,a,pre,lo0,ent,hist,lo,sel,kp,dk,x,⟨y,fresh,hd⟩,mt⟩
      have hd28 : SysTransition.Handler y 28 0x200cae x := by rw [nr] at hd; exact hd
      exact afterDispatch p src chk call pre ent hist (by omega) sel kp dk fresh hd28 mt nr)
  exact ⟨c0+183+m,by omega,total⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap
