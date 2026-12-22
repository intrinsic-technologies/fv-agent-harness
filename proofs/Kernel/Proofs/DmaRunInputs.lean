import Kernel.Proofs.CheckedEna
import Kernel.Proofs.Memory
import Kernel.Spec.Guarantees.Tx

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192

variable {cfg : Ena.Config} {m : Ram} {p : Addr}

def InputByte (p : Addr) : Prop :=
  (0x1601000 ≤ p.toNat ∧ p.toNat < 0x1601800) ∨
  (0x1604000 ≤ p.toNat ∧ p.toNat < 0x1605000) ∨
  (0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000) ∨
  (0x1620000 ≤ p.toNat ∧ p.toNat < 0x1630000)

theorem descriptor_input {j : Nat}
    (hp : (⟨Tx.descriptorAtRank j, 16⟩ : PhysRange).contains p) : InputByte p := by
  change (BitVec.ofNat 64 (0x1604000 + 16 * (j % 256))).toNat ≤ p.toNat ∧
    p.toNat < (BitVec.ofNat 64 (0x1604000 + 16 * (j % 256))).toNat + 16 at hp
  rw [addr_nat (by omega)] at hp
  exact .inr (.inl (by omega))

theorem buffer_input {id : Nat} (hi : id < 32) (hp : (Tx.bufferRange id).contains p) :
    InputByte p := by
  change (BitVec.ofNat 64 (0x1620000 + 2048 * id)).toNat ≤ p.toNat ∧
    p.toNat < (BitVec.ofNat 64 (0x1620000 + 2048 * id)).toNat + 2048 at hp
  rw [addr_nat (by omega)] at hp
  exact .inr (.inr (.inr (by omega)))

def JournalAway (P : Addr → Prop) (ws : List DmaWrite) : Prop :=
  ∀ w ∈ ws, ¬ P w.addr

namespace JournalAway
variable {P : Addr → Prop} {xs ys : List DmaWrite}

theorem nil : JournalAway P [] := by simp [JournalAway]

theorem append (a : JournalAway P xs) (b : JournalAway P ys) : JournalAway P (xs ++ ys) :=
  fun w hw => (List.mem_append.mp hw).elim (a w) (b w)

theorem replay (h : JournalAway P xs) (m : Ram) : Frame P m (replayWrites m xs) := by
  induction xs generalizing m with
  | nil => exact .refl _
  | cons w xs ih =>
    exact (Frame.write m w.addr w.value (h w (.head _))).trans
      (ih (fun a ha => h a (.tail _ ha)) _)

theorem step {s : Kernel.Proofs.Checked.Ena.Step cfg m} (h : JournalAway P s.journal) : Frame P m s.ram := by
  rw [← s.replayed]
  exact h.replay m

theorem service {d : Ena.Device} {f : Option ByteArray} {i : Ena.Input}
    (h : JournalAway P (Kernel.Proofs.Checked.Ena.deviceJournal cfg d m f i)) :
    let io := applyBar0Writes cfg d m i
    Frame P m (deliverAsyncRx cfg io.nic io.ram f i).ram := by
  let io := applyBar0Writes cfg d m i
  let rx := deliverAsyncRx cfg io.nic io.ram f i
  have front : JournalAway P io.journal := fun w hw => h w (List.mem_append_left _ hw)
  have back : JournalAway P rx.journal := fun w hw => h w (List.mem_append_right _ hw)
  exact front.step.trans back.step

end JournalAway

end Kernel.Proofs.Direct.DmaRun
