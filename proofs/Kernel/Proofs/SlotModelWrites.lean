import Kernel.Proofs.Certificate
import Kernel.Proofs.SlotModelLeaves
import Kernel.Proofs.DescriptorsTables
import Kernel.Proofs.InterruptFrameMemory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution

open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

def Workspace (p : Addr) : Prop :=
  (0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x62a9f0) ∨
  (0x1220000 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨ Leaf p

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.bounds {p} (hp : Workspace p) :
    (0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x62a9f0) ∨
    (0x1220000 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
    (0x1c10000 ≤ p.toNat ∧ p.toNat < 0x2090000) :=
  hp.imp_right (fun h => h.imp_right Leaf.bounds)

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.input {p} (hp : Workspace p) : Inputs p := by
  unfold Inputs Direct.Workspace InitialArg inData inBSS
  have := hp.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.tables {p} (hp : Protected p) : ¬ Workspace p := by
  rcases hp with ⟨ha,hl⟩
  unfold BootPT.area at ha
  rintro (h | h | h)
  · omega
  · omega
  · exact hl h

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.code {p} (hp : imm p) : ¬ Workspace p := by
  unfold imm inText inRO at hp
  intro h
  have := h.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.descriptors {p} (hp : Descriptors.Area p) : ¬ Workspace p := by
  unfold Descriptors.Area at hp
  intro h
  have := h.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.scratch {p} (hp : NmiFrameBytes awsInterruptProfile p) :
    ¬ Workspace p := by
  rw [InterruptFrame.inside] at hp
  intro h
  have := h.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.device {w : InitialWorld} (hw : valid w) {p} (hp : NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    ¬ Workspace p := by
  unfold NicMemory at hp
  rw [nic_addr hw] at hp
  change DeviceSafe p at hp
  unfold DeviceSafe at hp
  intro h
  have := h.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.fixed {w : InitialWorld} (hw : valid w) {p} (hp : Fixed w p) :
    ¬ Workspace p := by
  rcases hp with hc | hk | ho
  · exact code hc
  · have := (payload_iff hw _ _).mp hk
    intro h
    have := h.bounds
    omega
  · intro h
    apply ho
    rcases h.bounds with hb | hs | ht
    · left
      change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
      omega
    · right
      left
      change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
      omega
    · right; right; left
      change 0x1a00000 ≤ p.toNat ∧ p.toNat < 0x21a00000
      omega

omit [Kernel.Proofs.NetworkConfig] in
theorem insideLeaf (s : Fin 16) {a : Addr} {n : Nat}
    (lo : (c6iMetalLayout.slotPml4 s).toNat + 0x3000 ≤ a.toNat)
    (hi : a.toNat + n ≤ (c6iMetalLayout.slotPml4 s).toNat + 0x43000) :
    Inside Workspace a n := by
  obtain ⟨a₀,b₀⟩ := BootPT.slot_bounds s
  unfold slotPtStride at b₀
  exact ⟨by omega,by omega, fun _ l h => .inr (.inr ⟨s,by omega,by omega⟩)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem insideCell (s : Fin 16) {p : Nat} (lo : 3 ≤ p) (hi : p < 67) (j : Fin 512) :
    Inside Workspace (SlotMap.cell s p j) 8 := by
  have := (SlotMap.cell_geometry s hi j).1
  exact insideLeaf s (by omega) (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem currentSlot : Inside Workspace 0x20d1f0 4 :=
  ⟨by decide, by decide, fun _ lo hi => .inl ⟨lo, Nat.lt_of_lt_of_le hi (by decide)⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem fpuOwner : Inside Workspace 0x20d1f8 4 :=
  ⟨by decide, by decide, fun _ lo hi => .inl
    ⟨Nat.le_trans (by decide) lo, Nat.lt_of_lt_of_le hi (by decide)⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem firstPush : Inside Workspace 0x123fff8 8 :=
  ⟨by decide, by decide, fun _ lo hi => .inr (.inl ⟨Nat.le_trans (by decide) lo, hi⟩)⟩

def Allowed : Write → Prop
  | .none => True
  | .store (n := n) a _ => Inside Workspace a (n / 8)

namespace Allowed

variable {d : Write}

omit [Kernel.Proofs.NetworkConfig] in
theorem keep (h : Allowed d) (m : Ram) :
    Frame (fun p => ¬ Workspace p) m (d.ram m) := by
  cases d with
  | none => exact .refl _
  | @store n a v =>
    change Inside Workspace a (n/8) at h
    exact fun p hp => memStore_getElem?_of_ne m a v p (fun i hi he => hp (he ▸ h.byte i hi))

omit [Kernel.Proofs.NetworkConfig] in
theorem log (h : Allowed d) (m : Uart.Bus) :
    (d.bus m).storesRev = d.journal.reverse ++ m.storesRev ∧
    (d.bus m).writesRev = m.writesRev := by
  cases d with
  | none => exact ⟨rfl,rfl⟩
  | @store n a v =>
    change Inside Workspace a (n/8) at h
    exact BusMemory.exact_log _ _ _ h.1

omit [Kernel.Proofs.NetworkConfig] in
theorem dest (h : Allowed d) {p : Addr} {b : UInt8} (hx : (p,b) ∈ d.journal) :
    Workspace p := by
  cases d with
  | none => cases hx
  | @store n a v =>
    change Inside Workspace a (n/8) at h
    obtain ⟨i,hi,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp hx
    exact h.byte i hi

end Allowed

end Kernel.Proofs.Direct.SlotModel
