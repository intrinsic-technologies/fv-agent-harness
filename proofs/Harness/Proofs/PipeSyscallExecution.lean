import Harness.Proofs.PipeHelperContracts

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
variable {j ticks : Nat}

def faultWord : Word := 0xfffffffffffffff2

def Requirements (r : KernelRun) (k n i j : Nat) (root ret high : Word)
    (d : Harness.Pipe) (wr : Bool) (addr asked : Word) : Choice → Prop
  | .stop .. => True
  | .copy _ =>
    if wr then WriteRule r k n j root ret high d addr asked else
      CheckRule r k n i root ret d addr asked ∧
      (status r k (checkEnd n i) = 0 → ReadRule r k n i j root ret high d addr asked)

def Result (r : KernelRun) (k n i j : Nat) (root ret high : Word)
    (d : Harness.Pipe) (wr : Bool) : Choice → Prop
  | .stop ticks v => 0 < ticks ∧ Receipt r k n (n+(ticks-1)) (n+ticks) root ret v d .idle
  | .copy len =>
    0 < len ∧ len ≤ 4096 ∧
    if wr then
      let u := afterWrite n j
      if status r k u = 0 then Sent r k n u root ret high d len
      else Receipt r k n (u+3) (u+8) root ret faultWord d .idle
    else
      if status r k (checkEnd n i) = 0 then
        let u := afterRead n i j len
        if status r k u = 0 then Received r k n u root ret high d len
        else Receipt r k n (u+2) (u+11) root ret faultWord d .idle
      else Receipt r k n (afterCheck n i+7) (afterCheck n i+8) root ret faultWord d .idle

theorem Syscall.execute (h : Syscall r (k+n) root ret d wr addr asked)
    (o : Ordinary r) (w : Window r k n d)
    (calls : Requirements r k n i j root ret high d wr addr asked
      (decision r (k+n) d wr asked)) :
    Result r k n i j root ret high d wr (decision r (k+n) d wr asked) := by
  cases eq : decision r (k+n) d wr asked with
  | stop ticks x => exact ⟨(h.stop o w.area w.bound eq).1,h.silent o w eq⟩
  | copy size =>
    rw [eq] at calls
    cases wr with
    | true =>
      have both := h.write o w eq (show WriteRule r k n j root ret high d addr asked from calls)
      obtain ⟨rfl,pos,_⟩ := h.workingWrite o w.area eq
      refine ⟨amount_positive pos,amount_bound _,?_⟩
      rw [ite_eq_left rfl]
      exact iteInduction both
    | false =>
      have rules : CheckRule r k n i root ret d addr asked ∧
          (status r k (checkEnd n i) = 0 → ReadRule r k n i j root ret high d addr asked) := calls
      obtain ⟨rfl,pos,live,_⟩ := h.workingRead o w.area w.bound eq
      refine ⟨?_,Nat.le_trans (Nat.min_le_right _ _) (amount_bound _),?_⟩
      · have := amount_positive pos
        unfold takeCount
        omega
      rw [ite_eq_right (by decide)]
      split
      · rename_i ok
        exact iteInduction (h.read o w eq rules.1 ok (rules.2 ok))
      · rename_i fault
        exact (h.probe o w eq rules.1).1 fault
where
  iteInduction {c a b : Prop} [Decidable c] (both : (c → a) ∧ (¬c → b)) :
      if c then a else b := by
    split
    · exact both.1 (by assumption)
    · exact both.2 (by assumption)

end JobChannel.HTTPS.Agent.Low
