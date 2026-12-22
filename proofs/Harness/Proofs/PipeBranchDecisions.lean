import Harness.Proofs.PipeReadExecution

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes Loop
variable {u l : Nat} {w : Word} {mem mem' : Ram}
variable {d : Harness.Pipe} {wr : Bool} {entry depth : Nat} {ret : Word}
variable {addr asked : Word}
variable {high : Word} {len : Nat} {response : Word}

inductive Choice where
  | stop (ticks : Nat) (word : Word)
  | copy (count : Nat)
  deriving DecidableEq, Repr

def choose (wr reader writer : Bool) (asked : Word) (occ : Nat) : Choice :=
  if wr then
    if reader then
      if asked = 0 then .stop 39 0
      else if occ + amount asked ≤ 4096 then .copy (amount asked) else .stop 43 parked
    else .stop 37 broken
  else if asked = 0 then .stop 44 0
  else if occ = 0 then .stop 52 (emptyResult writer)
  else .copy (min occ (amount asked))

def decision (r : KernelRun) (k : Nat) (d : Harness.Pipe) (wr : Bool) (asked : Word) : Choice :=
  let b := (sampleAt r k d).buffer
  choose wr b.reader b.writer asked b.used

theorem Syscall.stop {ticks : Nat} (h : Syscall r k root ret d wr addr asked) (o : Ordinary r)
    (space : Area (r.state k).cpu.external d) (bound : used r k d ≤ 4096)
    (stop : decision r k d wr asked = .stop ticks response) :
    0 < ticks ∧ Quiet r k (k+ticks) root ret response := by
  unfold decision choose at stop
  dsimp only at stop
  cases wr with
  | false =>
    by_cases zero : asked = 0
    · subst asked
      simp only [Bool.false_eq_true,ite_false,ite_true] at stop
      cases stop
      exact ⟨by decide,h.zeroRead o⟩
    by_cases empty : used r k d = 0
    · unfold used at empty
      simp only [Bool.false_eq_true,ite_false,zero,empty,ite_true] at stop
      cases stop
      exact ⟨by decide,h.emptyRead o zero space empty⟩
    unfold used at empty
    simp only [Bool.false_eq_true,ite_false,zero,empty] at stop
    cases stop
  | true =>
    cases rd : (sampleAt r k d).buffer.reader with
    | false =>
      simp only [rd,Bool.false_eq_true,ite_false,ite_true] at stop
      cases stop
      exact ⟨by decide,h.retired o rd⟩
    | true =>
      by_cases zero : asked = 0
      · subst asked
        simp only [rd,ite_true] at stop
        cases stop
        exact ⟨by decide,h.zeroWrite o rd⟩
      by_cases fit : used r k d + amount asked ≤ 4096
      · unfold used at fit; simp only [rd,zero,fit,ite_true,ite_false] at stop; cases stop
      unfold used at fit
      simp only [rd,zero,fit,ite_false,ite_true] at stop
      cases stop
      exact ⟨by decide,h.full o rd space bound (Nat.lt_of_not_ge fit)⟩

theorem Syscall.workingWrite (h : Syscall r k root ret d true addr asked) (o : Ordinary r)
    (space : Area (r.state k).cpu.external d)
    (step : decision r k d true asked = .copy len) :
    len = amount asked ∧ asked ≠ 0 ∧ used r k d + amount asked ≤ 4096 ∧
    Body r k (k+37) root 0x202856 ret d true addr asked 14 (stride d) := by
  have info : (sampleAt r k d).buffer.reader = true ∧ asked ≠ 0 ∧
      used r k d + amount asked ≤ 4096 ∧ amount asked = len := by
    simp only [decision,choose,ite_true] at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    split at step <;> try contradiction
    exact ⟨by assumption,by assumption,by assumption,Choice.copy.inj step⟩
  obtain ⟨rd,pos,fit,rfl⟩ := info
  exact ⟨rfl,pos,fit,h.positiveWrite o rd pos space fit⟩

theorem Syscall.workingRead (h : Syscall r k root ret d false addr asked) (o : Ordinary r)
    (space : Area (r.state k).cpu.external d) (bound : used r k d ≤ 4096)
    (step : decision r k d false asked = .copy len) :
    len = takeCount r k d asked ∧ asked ≠ 0 ∧ used r k d ≠ 0 ∧
    MinRead r k (k+41) root ret d addr asked := by
  have info : asked ≠ 0 ∧ used r k d ≠ 0 ∧ takeCount r k d asked = len := by
    simp only [decision,choose,Bool.false_eq_true,ite_false] at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    exact ⟨by assumption,by assumption,Choice.copy.inj step⟩
  obtain ⟨pos,ne,rfl⟩ := info
  exact ⟨rfl,pos,ne,h.positiveRead o pos space ne bound⟩

theorem Syscall.silent {ticks : Nat}
    (h : Syscall r (k+n) root ret d wr addr asked) (o : Ordinary r) (w : Window r k n d)
    (stop : decision r (k+n) d wr asked = .stop ticks response) :
    Receipt r k n (n+(ticks-1)) (n+ticks) root ret response d .idle := by
  obtain ⟨pos,done⟩ := h.stop o w.area w.bound stop
  cases ticks with
  | zero => omega
  | succ t =>
    rw [Nat.add_assoc] at done
    exact noTransfer w (t := n+t) (by omega) done

end JobChannel.HTTPS.Agent.Low
