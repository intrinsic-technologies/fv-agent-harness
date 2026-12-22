import Kernel.Proofs.FlowCertTransportEarlySample
import Kernel.Proofs.KeyWipeBridgeSteps

namespace Kernel.Proofs.Direct.NetRun.Early.Install
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions KeyHandoff Kernel.Proofs.Registry
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i j n : Nat} {o : StepObs}

theorem scrubOutside (ip : a.cpu.RIP = scrubPc n) (small : n < 5) :
    OutsideEntry a.cpu.RIP := by
  unfold OutsideEntry
  rw [ip]
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

variable [Kernel.Proofs.NetworkConfig]

theorem scrubWait (h : ScrubWait w e sig i a j c) (no : OutsideEntry a.cpu.RIP) :
    Span e sig (Kept (WipeCheck w e sig)) i a j c := by
  induction h with
  | start => exact .zero _ _
  | pause prev pre trip ih =>
    refine ih.trans (Kept.detour (P := WipeCheck w e sig) pre trip ?_
      (.inl (.enter pre trip)) (.inl (.leave trip))).span
    exact ⟨fun eq => no.1 (prev.resumeView.pc.symm.trans eq),
      fun eq => no.2 (prev.resumeView.pc.symm.trans eq)⟩

theorem scrubStores (h : ScrubRun w e sig i a n j c) :
    Span e sig (Kept (WipeCheck w e sig)) i a j c := by
  induction h with
  | start => exact .zero _ _
  | snoc prev wait store ih =>
    obtain ⟨_,issue,_⟩ := store.actual
    have no := scrubOutside store.pc issue.slot
    exact .snoc (ih.trans (scrubWait wait (scrubOutside prev.pc issue.slot))) store.edge
      ⟨⟨.inl (.store store),no.1⟩,no.2,
        store.frame.mono fun _ hp => Inputs.stable store.before.cpu.world (BudgetBytes.input hp)⟩

theorem retBudget (wit : Live.Witness w e sig 0x208c85 Form.ret i a c o) :
    Frame BudgetBytes a.cpu.external c.cpu.external := by
  obtain ⟨_,issue,svc⟩ := wit.service
  have ram : _ = a.cpu.external :=
    issue.ram.trans (show (raiseSignal (sig i) a).cpu.external = a.cpu.external from
      (raised_fields (sig i) a).2.2.2.2.1)
  have mem := svc.frame
  rw [ram] at mem
  exact mem.mono fun _ hp => (Inputs.stable wit.ready.cpu.world (BudgetBytes.input hp)).2

theorem wipeSteps (h : WipeReturned w e sig i a j c) :
    Span e sig (Kept (WipeCheck w e sig)) i a j c := by
  obtain ⟨_,_,_,_,_,rfl,post,wait,wit⟩ := h.steps
  refine .snoc ((scrubStores post.steps).trans (scrubWait wait ?_)) wit.edge
    ⟨⟨.inr wit,?_⟩,?_,retBudget wit⟩
  · unfold OutsideEntry
    rw [post.pc]
    decide
  · unfold PC.skip
    rw [wit.ip]
    decide
  · rw [wit.ip]
    decide

end Kernel.Proofs.Direct.NetRun.Early.Install
