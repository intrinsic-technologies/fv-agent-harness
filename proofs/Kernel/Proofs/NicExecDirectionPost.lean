import Kernel.Proofs.NicExecDirectionQueue
import Kernel.Proofs.NicExecDirectionRx
import Kernel.Proofs.NicBarControlString

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b x : PlatformState}

theorem toPostString (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (h : NicBar.Ready w e x) (pc : x.cpu.RIP = 0x209134)
    (ok : x.cpu.GPR[0].setWidth 32 ≠ 0) (counters : Counters x.cpu.external)
    (prep : RunService.Preparing e sig b i x) (events : NicBar.EventState 0 false x)
    (tx : EgressRun.BeforeTx e sig b i x) (mac : EgressRun.Adopted w e sig b i) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 2 i x
      (fun k z => StringStep x z ∧ ToPost w e sig b i x k z) := by
  apply (afterRxSqString (sig := sig) (i := i) he h pc ok).history.weaken
  rintro k z ⟨branch,_,fields,next⟩
  have quiet : Span e sig (Quiet w e sig) i x k z := branch.map fun _ _ _ _ _ g => g.1.1
  obtain ⟨ctl,credits⟩ := events.throughQuiet quiet
  have words := counters.frame (next.frame.mono fun _ hp => (counterProtected hb.1 hp).1)
  refine ⟨fields,branch,next,(prep.through quiet).1,words,ctl,credits,?_⟩
  exact branch.fold (NicBar.RxHistory w e sig b i x)
    ⟨tx,mac,rfl,fun _ lo hi => by omega⟩
    (fun _ _ _ _ prior edge g => historyGuard prior hb edge g.1)

theorem postRxPC (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (h : NicBar.Ready w e x) (pc : x.cpu.RIP = 0x209134)
    (ok : x.cpu.GPR[0].setWidth 32 ≠ 0) (base : x.cpu.GPR[14] = 0xa8000040)
    (counters : Counters x.cpu.external) (prep : RunService.Preparing e sig b i x)
    (events : NicBar.EventState 0 false x) (tx : EgressRun.BeforeTx e sig b i x)
    (mac : EgressRun.Adopted w e sig b i) :
    Resume.PlanCost e sig (PC.protect (AdminCheck w e sig)) 551 i x
      (fun j y => StringStep x y ∧ AtLink w e sig b i x j y) := by
  have start := toPostString he hb h pc ok counters prep events tx mac
  refine (start.map (Q := PC.protect (AdminCheck w e sig)) fun _ _ _ _ _ q =>
    ⟨.inr (.inr q.1),q.2⟩).bind (m := 549) ?_
  rintro k z ⟨branch,pre⟩
  have reg : (view z).reg 14 = 0xa8000040 :=
    (pre.advance.regs 14 (by decide) (by decide)).trans base
  have prog := LoaderBoundary.Direction.Checked.NicBar.Rx.fill
    (x := view z) pre.advance.pc pre.counters.rxTail pre.advance.ready.dmaBacked
  have run := NicBar.controlPlanString he pre.advance.ready pre.ready pre.advance.pc reg
    pre.counters.rxTail pre.control.state prog.direction
  apply (run.map (Q := PC.protect (AdminCheck w e sig)) (fun _ _ _ _ _ q =>
    ⟨q.1.elim Or.inl (fun bar => .inr (.inl bar)),q.2⟩)).weaken
  rintro j y ⟨fields,posted,ring,control,credits⟩
  exact ⟨branch.trans fields,pre.link hb base posted ring control credits⟩

end Kernel.Proofs.Direct.NicExec.Queue
