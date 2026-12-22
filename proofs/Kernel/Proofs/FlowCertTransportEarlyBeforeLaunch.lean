import Kernel.Proofs.FlowCertTransportEarlyScrubPlan
import Kernel.Proofs.FlowCertTransportEarlyScrubReturn
import Kernel.Proofs.RoleLoaderBudgetWipe

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions KeyHandoff Kernel.Proofs.Registry
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i j n : Nat} {o : StepObs}

theorem beforeLaunch (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) :
    ∃ up k c, k + 243 ≤ n ∧ RunGuardCold.AtConsoleReturn w e sig b up k c ∧
      Registry.FirstLaunch w e sig b up k c n (traceWith e sig b n) ∧
      Uncharged e sig b n (traceWith e sig b n) ∧
      Span e sig (SafeKept (Assembly.Tick w e sig b)) 0 b k c := by
  obtain ⟨s,z,path,le,up,_,_,call⟩ := KeyHandoff.before_user (b := b)
    (bootInstall hb sig).toPrefix rfl covered_zero
    (fun step => step.logged.1.kernel) (Nat.zero_le _) first.1
  have atS := path.traced (b₀ := b) rfl covered_zero
  obtain ⟨i,a,mid,hi,input⟩ := KeyHandoff.before_user (Install.scrubPlan call).toPrefix
    atS.2.1 atS.1 (fun step => step.logged.1.kernel) le first.1
  have joined := path.trans (mid.map (Q := SafeKept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ step => step.toSafe))
  have budget := joined.fold (fun _ x => Frame BudgetBytes b.cpu.external x.cpu.external)
    (.refl _) (fun _ _ _ _ prev _ step => prev.trans step.budget)
  obtain ⟨_,_,past,_,logs,_⟩ := call.key.atCall
  have atI := joined.traced (b₀ := b) rfl covered_zero
  obtain ⟨k,c,_,done,ret,time,launch,_,uncharged⟩ :=
    RoleLoader.Budget.wipe hb input call.key.segments past logs call.system call.debug
      call.device budget atI.2.1 atI.1 hi first
  exact ⟨up,k,c,time,ret,launch,uncharged,joined.trans ((Install.wipeSteps done).map
    (fun _ _ _ _ _ step => step.toSafe.relabel (Registry.Wipe.tick (b := b) step.logged.1)))⟩

end Kernel.Proofs.Direct.NetRun.Early
