import Kernel.Proofs.NetRunAssembly
import Kernel.Proofs.SysTransitionAssembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {j k l t n : Nat} {ip : Addr} {o : StepObs}

theorem Uncharged.getpid (h : Uncharged e sig b (j+1) (traceWith e sig b (j+1)))
    (hb : Booted pin w e b) (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 31) :
    ∃ m, (m = 0 ∨ m = 13) ∧
      Resume.PlanCost e sig (DispatchStep w e sig) (m+202) (j+1) (traceWith e sig b (j+1))
        (fun l c => Uncharged e sig b l c ∧
          WordAt c.cpu.external (Schedule.procTF i + 112) (History.pid (traceWith e sig b) j i) ∧
          ∃ k a, j+1+m ≤ k ∧ History.Scheduled w e sig b j i ip k a 202
            (History.pid (traceWith e sig b) j i) l c) := by
  obtain ⟨m,cost,entry⟩ := call.entry
  refine ⟨m,cost,?_⟩
  apply (entry.map (Q := DispatchStep w e sig) (fun _ _ _ _ _ x => .inl x)).history.bind
  rintro k x ⟨prefixPath,le,start⟩
  have run := History.getpidPlan start call.env nr
  apply (run.map (Q := DispatchStep w e sig) (fun _ _ _ _ _ y => .inr y.request.kernel)).history.weaken
  rintro l y ⟨path,_,post⟩
  exact ⟨h.queue hb call (prefixPath.trans path) post.queued,post.saved,k,x,le,post⟩

end Kernel.Proofs.Direct.NetRun
