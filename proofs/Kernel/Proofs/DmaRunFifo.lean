import Kernel.Proofs.CheckedEna
import Kernel.Spec.Guarantees.Dma

namespace Kernel.Proofs.Direct.DmaRun
open Kernel.Spec Kernel.Spec.Guarantees Kernel.Proofs.Checked.Ena
set_option autoImplicit false

structure BootIdle (d : Ena.Device) : Prop where
  read : d.ctrl.readRequest = none
  admin : d.ctrl.adminTail = none
  tail : d.ctrl.txTail = none
  pending : d.ctrl.txPending = []

def EventBudget (d : Ena.Device) : Prop :=
  d.ctrl.produced + d.ctrl.pendingEvents.length ≤ d.ctrl.credits ∧
  d.ctrl.credits ≤ d.ctrl.produced + 16

def EventSuffix (d z : Ena.Device) : Prop :=
  ∃ sent, d.ctrl.pendingEvents = sent ++ z.ctrl.pendingEvents ∧
    z.ctrl.produced = d.ctrl.produced + sent.length

def drained (d : Ena.Device) (up : Bool) : Ena.Device :=
  {d with ctrl := {d.ctrl with
    pendingEvents := d.ctrl.pendingEvents.tail, produced := d.ctrl.produced + 1, link := up}}

structure EventStep (d z : Ena.Device) (i : Ena.Input) (ws : List Ena.DmaWrite) : Prop where
  credits : z.ctrl.credits = d.ctrl.credits
  result :
    (z.ctrl.pendingEvents = d.ctrl.pendingEvents ∧ z.ctrl.produced = d.ctrl.produced ∧
      z.ctrl.link = d.ctrl.link ∧ Dma.aenqWrites ws = []) ∨
    ∃ ev rest, d.ctrl.pendingEvents = ev :: rest ∧ ev.size = 64 ∧ i.eventReady = true ∧
      z.ctrl.pendingEvents = rest ∧ z.ctrl.produced = d.ctrl.produced + 1 ∧
      (Dma.aenqWrites ws).map (fun x => x.addr.toNat) = Dma.aenqAddresses d.ctrl.produced ∧
      ∀ x ∈ Dma.aenqWrites ws, x.cause = .aenq d.ctrl.produced

variable {d z y : Ena.Device} {i : Ena.Input} {ws : List DmaWrite}

theorem EventSuffix.refl (d : Ena.Device) : EventSuffix d d := ⟨[],rfl,rfl⟩

theorem EventSuffix.trans (a : EventSuffix d z) (b : EventSuffix z y) : EventSuffix d y := by
  obtain ⟨xs,hx,first⟩ := a
  obtain ⟨ys,hy,last⟩ := b
  exact ⟨xs ++ ys,by rw [hx,hy,List.append_assoc],
    by rw [last,first,List.length_append,Nat.add_assoc]⟩

theorem EventSuffix.budget (h : EventSuffix d z) (paid : EventBudget d)
    (eq : z.ctrl.credits = d.ctrl.credits) : EventBudget z := by
  obtain ⟨sent,queue,inc⟩ := h
  unfold EventBudget at *
  rw [queue,List.length_append] at paid
  omega

theorem EventStep.suffix (h : EventStep d z i ws) : EventSuffix d z := by
  rcases h.result with ⟨same,count,_⟩ | ⟨ev,rest,old,_,_,next,inc,_⟩
  · exact ⟨[],same.symm,count⟩
  · exact ⟨[ev],by rw [next,old]; rfl,inc⟩

theorem EventStep.budget (h : EventStep d z i ws) (paid : EventBudget d) : EventBudget z :=
  h.suffix.budget paid h.credits

theorem EventStep.residual (h : EventStep d z i ws)
    (off : d.ctrl.disabled = true) (groups : d.ctrl.groups = 0)
    (off' : z.ctrl.disabled = true) (groups' : z.ctrl.groups = 0)
    (paid : EventBudget d) : Dma.aenqResidual d z i ws := by
  rcases h.result with same | ⟨ev,rest,old,sz,ready,next,inc,addresses,causes⟩
  · exact .inl same.2.2.2
  · have room := paid.1
    rw [old,List.length_cons] at room
    exact .inr ⟨ev,rest,off,groups,old,sz,by omega,paid.1,paid.2,ready,next,inc,
      h.credits,off',groups',addresses,causes⟩

theorem EventStep.online (h : EventStep d z i ws) (paid : EventBudget d)
    (old : (d.ctrl.credits = d.ctrl.produced + 16 ∧ d.ctrl.link = true) ∨
      (d.ctrl.produced + d.ctrl.pendingEvents.length ≤ d.ctrl.credits ∧
        d.ctrl.credits < d.ctrl.produced + 16)) :
    (z.ctrl.credits = z.ctrl.produced + 16 ∧ z.ctrl.link = true) ∨
    (z.ctrl.produced + z.ctrl.pendingEvents.length ≤ z.ctrl.credits ∧
      z.ctrl.credits < z.ctrl.produced + 16) := by
  rcases h.result with ⟨pend,count,level,_⟩ | ⟨_,_,_,_,_,_,inc,_⟩
  · rw [h.credits,pend,count,level]
    exact old
  · have room := paid.2
    exact .inr ⟨(h.budget paid).1,by rw [h.credits,inc]; omega⟩

end Kernel.Proofs.Direct.DmaRun
