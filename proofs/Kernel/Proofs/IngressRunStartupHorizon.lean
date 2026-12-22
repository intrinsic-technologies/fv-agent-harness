import Kernel.Proofs.IngressRunScrubWindow
import Kernel.Proofs.RegistryPCWipeDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions KeyHandoff
open SlotModel.Schedule (VisitStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y a : PlatformState} {k i : Nat} {I : Invariant} {up : Bool}

theorem Context.scheduledTick (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (ready : Registry.Scheduled w e sig b up i a)
    (plan : Resume.PlanCost e sig (Registry.FirstStep w e sig) 243 i a
      (BootPair.FirstVisit (Registry.FirstLaunch w e sig b up i a)))
    (lo : i ≤ k) (past : MacLog.PreUser (traceWith e sig b) k) : AtTick w e rx sig b k x y := by
  rcases ready.launchThrough plan lo with ⟨j,hi,_,_,_,exit⟩ | ⟨_,path,_⟩
  · exact (past j hi exit.entry.1.1).elim
  by_cases user : (traceWith e sig b (k+1)).cpu.CPL = 3
  · have first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) (k+1) :=
      ⟨user,fun t hi => past t (Nat.le_of_lt_succ hi)⟩
    obtain ⟨_,_,_,exit⟩ := ready.launchAt plan first
    refine ⟨?_,fun _ _ left right => ctx.launchedEffects pre exit.result left right⟩
    intro ring
    exact (past k (Nat.le_refl _) ((congrArg (fun a => a.cpu.CPL) ctx.left.actual).trans ring)).elim
  have step := (path.traced ready.state ready.covered).2.2 k lo (Nat.lt_succ_self _)
  rw [ctx.left.actual] at step
  apply ctx.visitTick (i := 0) (z := traceWith e sig b (k+1)) (o := obsWith e sig b k) pre
  rcases step with startup | last
  · exact .inl (.inr startup.1.1)
  rcases last.1.1 with kernel | issue
  · exact .inr (.inl kernel)
  exact (user issue.2.2).elim

theorem Context.scrubThroughStart (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (h : WipeCaller w e sig b up i a)
    (pc : a.cpu.RIP = 0x208c49) (tables : UserRun.TableFrame b a)
    (sys : UserState.System a.cpu) (dbg : a.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (dev : DmaRun.BootDevice e sig b up i a)
    (lo : i ≤ k) (past : MacLog.PreUser (traceWith e sig b) k) : AtTick w e rx sig b k x y := by
  have wipe := wipePlan (sig := sig) (i := i) ctx.left.initial.2.1 h.ready pc h.sp h.ret
  obtain ⟨j,_,hi,exit,_,_,ticks⟩ :=
    wipe.toPrefix.traceBound h.state h.covered (Nat.le_succ_of_le lo)
  rcases Nat.eq_or_lt_of_le hi with eq | lt
  · subst j
    have hit := ticks k lo (Nat.lt_succ_self _)
    rw [ctx.left.actual] at hit
    exact (ctx.wipeTick pre hit.1 hit.2).2.2
  have done := exit.resolve_left (Nat.ne_of_lt lt)
  obtain ⟨ready,_,plan⟩ :=
    Registry.Wipe.afterReturn ctx.left.initial h tables sys dbg dev done
  exact ctx.scheduledTick pre ready plan (Nat.le_of_lt_succ lt) past

end Kernel.Proofs.Direct.RunIngress
