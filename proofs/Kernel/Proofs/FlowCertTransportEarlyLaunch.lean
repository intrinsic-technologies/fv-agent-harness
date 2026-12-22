import Kernel.Proofs.FlowCertTransportEarlyBeforeLaunch
import Kernel.Proofs.FlowCertTransportEarlyLaunchPlan
import Kernel.Proofs.AssemblyEarlySafe

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry Kernel.Spec.Elf
open Kernel.Proofs.Direct.RunGuardCold
open Early.Launch
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 640000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {b a c : PlatformState} {k i j n : Nat} {o : StepObs} {ip sp : Addr}

theorem earlyHistory (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) :
    Uncharged e sig b n (traceWith e sig b n) ∧
    Span e sig (Early.SafeKept (Assembly.Tick w e sig b)) 0 b n (traceWith e sig b n) := by
  obtain ⟨_,k,a,time,ret,_,initial,past⟩ := Early.beforeLaunch hb first
  have plan := (launchPlan hb ret).map (Q := Early.SafeKept (Assembly.Tick w e sig b))
    fun _ _ _ _ _ s => (s.kept hb.1).toSafe.relabel (s.kept hb.1).logged.1.tick
  obtain ⟨j,c,path,le,done⟩ := KeyHandoff.before_user plan.toPrefix ret.sched.state
    ret.sched.covered (fun step => step.logged.1.kernel) (by omega) first.1
  have atJ := (path.traced ret.sched.state ret.sched.covered).2.1
  refine ⟨initial,?_⟩
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · exfalso
    apply first.2 j lt
    rw [atJ]
    exact done.user
  rw [atJ]
  exact past.trans path

theorem earlySafe (hb : Booted pin w e b) : EarlySafe e b := by
  intro alt cut i _ first t lt
  exact Early.SafeKept.history (earlyHistory hb first).2 (b := b) rfl covered_zero
    t (Nat.zero_le _) lt

end Kernel.Proofs.Direct.NetRun
