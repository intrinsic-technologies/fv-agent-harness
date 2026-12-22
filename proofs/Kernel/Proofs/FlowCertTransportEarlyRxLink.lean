import Kernel.Proofs.FlowCertTransportEarlyRxPost
import Kernel.Proofs.NicExecDirectionPost
import Kernel.Proofs.FlowCertTransportEarlyQueueAdvance

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicExec NicExec.Queue
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

theorem Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicBar.Rx.fromGuard
    {n : Nat} {x : View} {Q : View → Prop} (h : DirGuard n x Q) :
    GuardPath n x Q :=
  GuardPath.ofGuard h

kept_path NicBar.Rx.fill

variable [Kernel.Proofs.NetworkConfig]

theorem toPostStringKept (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (h : NicBar.Ready w e x) (pc : x.cpu.RIP = 0x209134)
    (ok : x.cpu.GPR[0].setWidth 32 ≠ 0) (counters : Counters x.cpu.external)
    (prep : RunService.Preparing e sig b i x) (events : NicBar.EventState 0 false x)
    (tx : EgressRun.BeforeTx e sig b i x) (mac : EgressRun.Adopted w e sig b i) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 2 i x
      (fun k z => StringStep x z ∧ ToPost w e sig b i x k z) := by
  apply (pcHistory (afterRxSqStringKept (sig := sig) (i := i) he h pc ok)).weaken
  rintro k z ⟨branch,_,fields,next⟩
  have quiet : Span e sig (Quiet w e sig) i x k z := branch.map fun _ _ _ _ _ g => g.1.1
  obtain ⟨ctl,credits⟩ := events.throughQuiet quiet
  have words := counters.frame (next.frame.mono fun _ hp => (counterProtected hb.1 hp).1)
  refine ⟨fields,branch,next,(prep.through quiet).1,words,ctl,credits,?_⟩
  exact branch.fold (NicBar.RxHistory w e sig b i x)
    ⟨tx,mac,rfl,fun _ lo hi => by omega⟩
    (fun _ _ _ _ prior edge g => historyGuard prior hb edge g.1)

theorem postRxPCKept (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (h : NicBar.Ready w e x) (pc : x.cpu.RIP = 0x209134)
    (ok : x.cpu.GPR[0].setWidth 32 ≠ 0) (base : x.cpu.GPR[14] = 0xa8000040)
    (counters : Counters x.cpu.external) (prep : RunService.Preparing e sig b i x)
    (events : NicBar.EventState 0 false x) (tx : EgressRun.BeforeTx e sig b i x)
    (mac : EgressRun.Adopted w e sig b i) :
    Resume.PlanCost e sig (Kept (AdminCheck w e sig)) 551 i x
      (fun j y => StringStep x y ∧ AtLink w e sig b i x j y) := by
  have start := toPostStringKept he hb h pc ok counters prep events tx mac
  refine (start.map (Q := Kept (AdminCheck w e sig)) fun _ _ _ _ _ q =>
    q.relabel (.inr (.inr q.logged.1))).bind (m := 549) ?_
  rintro k z ⟨branch,pre⟩
  have reg : (view z).reg 14 = 0xa8000040 :=
    (pre.advance.regs 14 (by decide) (by decide)).trans base
  have prog := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicBar.Rx.fill
    (x := view z) pre.advance.pc pre.counters.rxTail pre.advance.ready.dmaBacked
  have run := controlPlanStringKept he pre.advance.ready pre.ready pre.advance.pc reg
    pre.counters.rxTail pre.control.state prog.direction
  apply (run.map (Q := Kept (AdminCheck w e sig)) (fun _ _ _ _ _ q =>
    q.relabel (q.logged.1.elim Or.inl (fun bar => .inr (.inl bar))))).weaken
  rintro j y ⟨fields,posted,ring,control,credits⟩
  exact ⟨branch.trans fields,pre.link hb base posted ring control credits⟩

end Kernel.Proofs.Direct.NetRun.Early
