import Kernel.Proofs.SlotUcBranch
import Kernel.Proofs.TableFrameSlots

namespace Kernel.Proofs.Direct.SlotModel
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def Leaf (p : Addr) : Prop :=
  ∃ s : Fin 16, (c6iMetalLayout.slotPml4 s).toNat + 0x3000 ≤ p.toNat ∧
      p.toNat < (c6iMetalLayout.slotPml4 s).toNat + 0x43000

def Protected (p : Addr) : Prop := BootPT.area p ∧ ¬ Leaf p

variable {m n : Ram} {s : Fin 16} {p : Addr}

theorem Leaf.bounds (hp : Leaf p) : 0x1c10000 ≤ p.toNat ∧ p.toNat < 0x2090000 := by
  obtain ⟨s,lo,hi⟩ := hp
  obtain ⟨a,b⟩ := BootPT.slot_bounds s
  unfold slotPtStride at b
  omega

theorem Protected.boot (hp : BootPT.used p) : Protected p := by
  refine ⟨hp.area,fun leaf => ?_⟩
  have := leaf.bounds
  unfold BootPT.used at hp
  omega

theorem Protected.devices (hp : BootPT.ucUsed p) : Protected p := by
  refine ⟨hp.area,fun leaf => ?_⟩
  have := leaf.bounds
  have := hp.bounds
  omega

theorem Protected.header (s : Fin 16) {q : Nat} (hq : q < 3) (j : Fin 512)
    (i : Nat) (hi : i < 8) : Protected (SlotMap.cell s q j + BitVec.ofNat 64 i) := by
  obtain ⟨addr,upper⟩ := SlotMap.cell_geometry s (by omega : q < 67) j
  have lo := (BootPT.slot_bounds s).1
  unfold Protected Leaf BootPT.area
  rw [addr_sum _ _ (by omega)]
  refine ⟨by omega,?_⟩
  rintro ⟨t,h₁,h₂⟩
  by_cases eq : s = t
  · subst t
    omega
  have disj := c6iMetalLayout_slotTables.2.2.2.2.2 s t eq
  change (c6iMetalLayout.slotPml4 s).toNat + 0x48000 ≤ (c6iMetalLayout.slotPml4 t).toNat ∨
    (c6iMetalLayout.slotPml4 t).toNat + 0x48000 ≤ (c6iMetalLayout.slotPml4 s).toNat at disj
  omega

theorem Protected.supervisor (h : SlotSupervisor.Branch m s) (hf : Frame Protected m n) :
    SlotSupervisor.Branch n s :=
  ⟨h.root.frame hf (header s (by decide) 0),h.ptr.frame hf (header s (by decide) 0)⟩

theorem Protected.mmio (h : SlotUc.Branch m s) (hf : Frame Protected m n) :
    SlotUc.Branch n s :=
  ⟨h.root.frame hf (header s (by decide) 0),h.nic.frame hf (header s (by decide) 2),
   h.uart.frame hf (header s (by decide) 3)⟩

end Kernel.Proofs.Direct.SlotModel
