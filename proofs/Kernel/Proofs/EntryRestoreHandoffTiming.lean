import Kernel.Proofs.NicExecPreserve
import Kernel.Proofs.EntryRestoreRepTiming

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore
open X86 X86.Machine X86.Helpers X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open NicExec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i j k n m : Nat} {o : StepObs}

namespace Rep.Wipe

omit [Kernel.Proofs.NetworkConfig] in
theorem Timing.append {p q : Prop} (first : Timing sig i p n j)
    (second : Timing sig j q m k) (pos : 0 < n) (no : ¬ q) :
    Timing sig i p (n+m) k := by
  rw [eq_false no] at second
  induction first with
  | done => omega
  | @issue i pending n j clear rest ih =>
    rw [Nat.succ_add]
    apply Timing.issue clear
    cases n with
    | zero =>
      cases rest
      rw [Nat.zero_add]
      exact second
    | succ n => exact ih second (Nat.succ_pos _)
  | pause ev _ ih =>
    have combined := ih second pos
    rw [Nat.succ_add] at combined ⊢
    exact .pause ev combined

end Rep.Wipe

namespace Handoff
open Rep.Wipe (Timing)

theorem quietES (h : Quiet w e sig i a c o) : c.cpu.ES = a.cpu.ES := by
  have same : (raiseSignal (sig i) a).cpu.ES = a.cpu.ES := by
    rcases sig i with _ | (_ | _) <;> rfl
  cases h with
  | issue _ wit =>
    obtain ⟨_,issue,svc⟩ := wit.service
    rw [svc.cpu]
    exact Eq.trans (congrArg (·.ES) issue.raw.fixed) same
  | enter _ t => rw [t.enter.cpu]; exact same
  | leave t => rw [t.leave.cpu]; exact same

structure Timed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (n i : Nat) (b : PlatformState) (Q : View → Prop) (j : Nat) (c : PlatformState) : Prop where
  ready : Live.Ready w e c
  clear : 0 < n → ¬ Resume.Pending c
  timing : Timing sig i (Resume.Pending b) n j
  path : Span e sig (Guarded w e sig) i b j c
  final : ∃ y, Q y ∧ Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external

variable {Q : View → Prop}

theorem Timed.es (h : Timed w e sig n i b Q j c) : c.cpu.ES = b.cpu.ES :=
  h.path.fold (fun _ a => a.cpu.ES = b.cpu.ES) rfl
    (fun _ _ _ _ prev _ guard => (quietES guard.1).trans prev)

theorem Timed.cr3 (h : Timed w e sig n i b Q j c) : c.cpu.CR3 = b.cpu.CR3 :=
  h.path.fold (fun _ a => a.cpu.CR3 = b.cpu.CR3) rfl
    (fun _ _ _ _ prev _ guard => guard.1.cr3.trans prev)

theorem Timed.frame (h : Timed w e sig n i b Q j c) (keep : ∀ y, Q y → y.ram = b.cpu.external) :
    Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
  obtain ⟨y,hy,_,fr⟩ := h.final
  rw [keep y hy] at fr
  exact fr

end Handoff
end Kernel.Proofs.Direct.EntryRestore
