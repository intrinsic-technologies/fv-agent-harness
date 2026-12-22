import Kernel.Proofs.ZeroPage
import Kernel.Proofs.SlotSites
import Kernel.Proofs.SlotMapGeometry

namespace Kernel.Proofs.Direct.SlotInit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

open SlotMap

def pages (s : Fin 16) (p : Addr) := Window (c6iMetalLayout.slotPml4 s).toNat (67*4096) p

def outside (s : Fin 16) (p : Addr) := ¬ pages s p ∧ ¬ Window 0x123ff90 16 p

def cleared (s : Fin 16) (k : Nat) (m : Ram) :=
  ∀ p, p < k → ∀ i, WordAt m (cell s p i) 0

def delta (k : Nat) : Addr := bump (4096*k) - 4096#64

def dest (k : Nat) : Addr := if k = 67 then 0x205100 else 0x2050e0

structure Clear (s : Fin 16) (x : View) (k : Nat) (y : View) : Prop where
  pc : y.pc = dest k
  base : y.regs[3] = c6iMetalLayout.slotPml4 s
  stack : y.regs[4] = 0x123ffa0
  count : y.regs[14] = delta k
  keep : KeepsRegs [0,1,7,14] x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  data : cleared s k y.ram
  frame : Frame (outside s) x.ram y.ram

variable {s : Fin 16} {x y z t : View} {k : Nat}

theorem next_delta (k : Nat) : delta k + 4096#64 = delta (k+1) := by
  unfold delta
  rw [BitVec.sub_add_cancel,Nat.mul_succ,← bump_add]
  exact (BitVec.add_sub_cancel _ 4096#64).symm

theorem page_address (k : Nat) (b : Addr) :
    delta k + b + 4096#64 = b + BitVec.ofNat 64 (4096*k) := by
  rw [BitVec.add_comm (delta k),BitVec.add_assoc]
  exact congrArg (b + ·) (BitVec.sub_add_cancel (bump (4096*k)) 4096)

theorem delta_less (h : k < 67) :
    (if condHolds 2 (cmpSpec (delta (k+1)) 0x42000#64)
      then 0x2050e0#64 else 0x205100#64) = dest (k+1) := by
  have eq : delta (k+1) = bump (4096*k) := by
    rw [← next_delta,delta,BitVec.sub_add_cancel]
  rw [eq]
  change (if decide ((BitVec.ofNat 64 (4096*k)).toNat < 0x42000) then _ else _) = _
  rw [addr_nat (by omega)]
  unfold dest
  simp only [decide_eq_true_eq]
  split <;> split <;> first | rfl | omega

theorem bounds (s : Fin 16) (k : Nat) (hk : k < 67) :
    0x1c10000 ≤ (table s k).toNat ∧ (table s k).toNat + 4096 ≤ 0x2090000 := by
  obtain ⟨eq,_,hi⟩ := table_geometry s hk
  have := (BootPT.slot_bounds s).1
  omega

theorem workspace (s : Fin 16) (k : Nat) (hk : k < 67) :
    Inside Workspace (table s k) 4096 := by
  have := bounds s k hk
  exact ⟨by omega,by omega, fun p lo hi => by unfold Workspace; omega⟩

structure Called (s : Fin 16) (y : View) (k : Nat) (t : View) : Prop where
  inputs : ZeroPage.Caller 0x123ff90 0x2050f0 (table s k) t
  regs : KeepsRegs [4,7] y.regs t.regs
  flags : ∃ f : StatusFlags, t.flags = f.store y.flags
  mem : t.ram = memStore y.ram 0x123ff98 0x2050f0#64

theorem call (hk : k < 67) (h : Clear s x k y) : Cert 3 y (Called s y k) := by
  have pc : y.pc = 0x2050e0 := h.pc.trans (by simp [dest,Nat.ne_of_lt hk])
  have bound := bounds s k hk
  apply Cert.atPc pc
  slot_call [h.stack,h.count,h.base,page_address]
  apply Cert.done
  simp only [h.stack]
  refine ⟨⟨rfl,?_,?_,workspace s k hk,?_,?_,by decide,?_⟩,?_,?_,rfl⟩
  · simp
  · simp [table]
  · direct_bounds
  · simp [Separate]; omega
  · exact word64_at _ _ _
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · exact ⟨_,rfl⟩

theorem Clear.cell_keep (h : Clear s x k y) (hk : k < 67)
    (c : Called s y k z) (ret : ZeroPage.Post 0x123ff90 0x2050f0 (table s k) z t) :
    cleared s (k+1) t.ram := by
  intro p hp i
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hp) with rfl|lt
  · exact ret.cleared i.val i.isLt
  · have early := (BootPT.slot_bounds s).1
    have head := (table_geometry s hk).1
    have loc := (cell_geometry s (show p < 67 by omega) i).1
    have low : 0x1c10000 ≤ (cell s p i).toNat := by omega
    have saved : WordAt z.ram (cell s p i) 0 := by
      rw [c.mem]
      apply (h.data p lt i).past
      simp [Separate]; omega
    apply saved.frame ret.frame
    intro j hj
    unfold ZeroPage.outside ZeroPage.away Window
    rw [addr_sum _ _ (by omega)]
    simp only [BitVec.reduceToNat]
    omega

theorem Clear.carry (h : Clear s x k y) (hk : k < 67)
    (c : Called s y k z) (ret : ZeroPage.Post 0x123ff90 0x2050f0 (table s k) z t) :
    Frame (outside s) x.ram t.ram := by
  have addr := (table_geometry s hk).1
  apply h.frame.trans
  have before : Frame (outside s) y.ram z.ram := by
    rw [c.mem]
    exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun p hp lo hi => by
      apply hp.2
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window; omega
  apply before.trans
  apply ret.frame.mono
  intro p hp
  unfold outside pages Window at hp
  unfold ZeroPage.outside ZeroPage.away Window
  simp only [BitVec.reduceToNat]
  omega

end Kernel.Proofs.Direct.SlotInit
