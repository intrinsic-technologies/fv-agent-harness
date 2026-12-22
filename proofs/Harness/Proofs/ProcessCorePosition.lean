import Harness.Proofs.ProcessPinned
import Harness.Proofs.ProcessCoreAgree
import Kernel.Proofs.ProcessPendingNmi
import Kernel.Proofs.ProcessSwitchInterrupt

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution Kernel.Spec.Platform Harness.Spec.Runtime
open JobChannel.Broker.Linked.Binary JobChannel.Startup JobChannel.Controller
open _root_.Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)

variable {r : KernelRun} {k n i j : Nat} {s t u : CPU}

def LiveFlags (s : CPU) := (Compiled.incoming s.RIP).getLsbD

structure Position (r : KernelRun) (k n i : Nat) (s : CPU) : Prop
    extends Boundary r k n i (LiveFlags s) s where
  clear : ExecClear (r.state (k+i)).cpu

def Reaches (r : KernelRun) (k n i : Nat) (s : CPU) :=
  Silent r k i n ∨ ∃ j, Silent r k i j ∧ Position r k n j s

theorem Reaches.prepend (h : Reaches r k n j s) (gap : Silent r k i j) :
    Reaches r k n i s := by
  rcases h with last | ⟨l,idle,z⟩
  · exact .inl (gap.trans last)
  · exact .inr ⟨l,gap.trans idle,z⟩

theorem boot_fixed (r : KernelRun) :
    Booted Kernel.Proofs.Direct.pin r.world r.env r.initial := by
  rw [Kernel.Proofs.Direct.pin_eq_pinned]
  exact r.boot

theorem Scheduled.masked (trace : Scheduled r k n) (hi : i ≤ n) :
    interruptFlag (steppedWith r.env r.signals r.initial (k+i)).cpu = 0#1 := by
  have mask := trace.kernel.confinement.confinement.interruptsClear _ _ r.signals _ r.boot
    (k+i) (trace.covered.mono (by omega))
  change interruptFlag (raiseSignal (r.signals (k+i)) (r.state (k+i))).cpu = 0#1
  cases r.signals (k+i) with
  | none => exact mask
  | some sig => cases sig <;> exact mask

theorem Position.ready (p : Position r k n i s) (trace : Scheduled r k n) :
    Silent r k i n ∨ ∃ j, Silent r k i j ∧ Position r k n j s ∧ j < n ∧
      (steppedWith r.env r.signals r.initial (k+j)).cpu.Current_Event ≠ .NMI_Event := by
  have boot := boot_fixed r
  have carry (a b : Nat) (hi : b ≤ n) (delay : k+b = k+a+2)
      (visit : ProcessView.Next r.state 2 (k+a) (k+b)) (no : ¬ Call large r.state 2 (k+a))
      (h : ExecClear (r.state (k+a)).cpu) : ExecClear (r.state (k+b)).cpu := by
    have noPin : ¬ Call Kernel.Proofs.Direct.pin r.state 2 (k+a) := by
      rw [Kernel.Proofs.Direct.pin_eq_pinned]
      exact no
    obtain ⟨⟨mov,single,rep⟩,flags⟩ := Kernel.Proofs.Direct.ProcessSwitch.interruptClear
      boot (trace.covered.mono (show k+b ≤ k+n by omega)) visit (by omega) noPin
      ⟨h.repeatClear,h.movss⟩
    refine ⟨mov,single,?_,?_,rep⟩
    · change Prelude.RFLAGS.TrapFlagClear (traceWith r.env r.signals r.initial (k+b)).cpu.RFLAGS
      rw [flags]
      exact h.tf
    · change Prelude.RFLAGS.ResumeFlagClear (traceWith r.env r.signals r.initial (k+b)).cpu.RFLAGS
      rw [flags]
      exact h.rf
  rcases p.toBoundary.skip (P := fun a => ExecClear (r.state (k+a)).cpu) trace p.clear carry with
    done | ⟨j,idle,z,lt,miss,clear⟩
  · exact .inl done
  refine .inr ⟨j,idle,⟨z,clear⟩,lt,fun event => miss ?_⟩
  exact Kernel.Proofs.Direct.ProcessBoundary.pendingNmi_kernel boot
    (trace.covered.mono (show k+j+1 ≤ k+n by omega)) z.user event clear.movss clear.singleStep

theorem Position.successor (z : Position r k n j s) (lt : j < n)
    (user : User r.state (k+j+1) 2) (clear : ExecClear (r.state (k+j+1)).cpu)
    (aligned : Aligned (LiveFlags t) (r.state (k+j+1)) t) :
    Reaches r k n j t := by
  have gap : Silent r k j (j+1) := by
    refine ⟨Nat.le_succ _,?_⟩
    intro a lo hi call
    have eq : a = j := by omega
    subst a
    exact (show (0 : Int) ≠ 3 by decide) (call.2.2.1.symm.trans user.1)
  refine .inr ⟨j+1,gap,⟨⟨lt,?_,z.before.silent gap,?_⟩,?_⟩⟩
  · rw [←Nat.add_assoc]
    exact user
  · rw [←Nat.add_assoc]
    exact aligned
  · rw [←Nat.add_assoc]
    exact clear

end JobChannel.HTTPS.Agent.ProcessCore
