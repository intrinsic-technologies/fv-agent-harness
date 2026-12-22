import Kernel.Proofs.DmaRunDoorView
import Kernel.Proofs.DmaRunTeardownWire
import Kernel.Proofs.NetRunDestroy

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}
  {d : Ena.Device} {n : Nat}

def OrderAt (n : Nat) (d : Ena.Device) : Prop :=
  n ≤ 12 → d.ctrl.failed = false →
    (d.resetFinished = true → d.resetting = false) ∧
    d.ctrl.txSqDestroyed = decide (n = 12) ∧ d.ctrl.txCqDestroyed = false ∧
    (11 ≤ n → d.resetFinished = true ∧ d.ctrl.disabled = true)

def Ordered (d : Ena.Device) : Prop := OrderAt d.adminHead d

theorem Ordered.pending (h : Ordered d) (c : DestroyCommand)
    (head : d.adminHead = c.index) (clean : d.ctrl.failed = false) :
    NetRun.Destroy.Pending c (post d c) := by
  unfold Ordered at h
  rw [head] at h
  obtain ⟨reset,sq,cq,ok⟩ := h (by cases c <;> decide) clean
  obtain ⟨done,disabled⟩ := ok (by cases c <;> decide)
  refine ⟨reset done,done,disabled,clean,head,rfl,?_,fun _ => cq⟩
  change d.ctrl.txSqDestroyed = (c == .cq)
  rw [sq]
  cases c <;> rfl

theorem Ordered.view {z : Ena.Device} (h : Ordered d)
    (eq : adminView z = adminView d) : Ordered z := by
  change Ordered (adminView z)
  rw [eq]
  exact h

theorem Ordered.command (h : Ordered s.nic) (cmd : ByteArray) (out : Nat)
    (head : s.nic.adminHead = 11) (fields : DestroyFields .sq cmd)
    (code : (adminCommand s cmd out).2 = 0) :
    OrderAt (s.nic.adminHead + 1) (adminCommand s cmd out).1.nic := by
  obtain ⟨op,idx,dir⟩ := fields
  unfold Ordered at h
  rw [head] at h ⊢
  revert code
  simp only [adminCommand,op]
  simp [destroySq,Id.run,pure,dir,idx,queue]
  split
  · split
    · intro code; contradiction
    · intro _ _ clean
      obtain ⟨reset,_,cq,ready⟩ := h (by decide) clean
      exact ⟨reset,rfl,cq,fun _ => ready (by decide)⟩
  · intro code; contradiction

end Kernel.Proofs.Direct.DmaRun
