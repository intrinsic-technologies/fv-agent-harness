import Harness.Proofs.IrqCoreJournal
import Harness.Spec.Agent.Confinement

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device
variable {r : KernelRun} {k l : Nat}

theorem HandlerTick.noIssue (h : HandlerTick r k) (o : ScheduledKernel r) : NoIssue r k := by
  constructor
  intro σ m action sync env empty count
  apply Device.quiet sync env _ empty
  · rw [prints_eq (Device.scheduled o.booted _ _ h.covered),h.uart]
    exact count
  · intro mem found x hit
    have cfg : m.bus.cfg = Boot.card r.world.deviceMac :=
      (congrArg NicState.cfg sync.device.nic.symm).trans (cfg_fixed _ _)
    rw [cfg] at hit
    have off := stack_outside_ist2 (Nat.le_trans (by decide) (Boot.siteBounds hit).1)
    exact ((o.journal h.covered).memory mem found x (fun v store => off (h.stores _ v store))).symm

theorem HandlerTick.frame (h : HandlerTick r k) (o : ScheduledKernel r) (x : Word)
    (prot : Direct.Protected x) (off : ¬ Ist2Frame x) :
    (r.state (k+1)).cpu.external[x]? = (r.state k).cpu.external[x]? :=
  (o.journal h.covered).frame x prot (fun v store => off (h.stores _ v store))

theorem NmiPair.first (h : NmiPair r k) : HandlerTick r k :=
  ⟨h.covered.mono (Nat.le_succ _),h.store_in_frame,h.uart,h.silent,h.reads⟩

theorem NmiPair.second (h : NmiPair r k) : HandlerTick r (k+1) :=
  ⟨h.covered,by intro a b store; rw [h.empty] at store; contradiction,h.retUart,h.retSilent,h.retReads⟩

theorem NmiBurst.inside (h : NmiBurst r k l) (j : Nat) (lo : k ≤ j) (hi : j < l) :
    HandlerTick r j := by
  induction h with
  | nil => omega
  | @cons k l pair _ ih =>
    rcases (show j = k ∨ j = k+1 ∨ k+2 ≤ j by omega) with rfl|rfl|more
    · exact pair.first
    · exact pair.second
    · exact ih more hi

theorem NmiBurst.quiet (h : NmiBurst r k l) (o : ScheduledKernel r) (j : Nat)
    (lo : k ≤ j) (hi : j < l) : NoIssue r j :=
  (h.inside j lo hi).noIssue o

theorem NmiBurst.tick (h : NmiBurst r k l) (o : ScheduledKernel r) (j : Nat)
    (lo : k ≤ j) (hi : j < l) (x : Word) (low : x.toNat < 0x1200000) :
    (r.state (j+1)).cpu.external[x]? = (r.state j).cpu.external[x]? :=
  (h.inside j lo hi).frame o x (.inl (by omega)) (outside_ist2 low)

end JobChannel.HTTPS.Agent.Low
