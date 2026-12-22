import Kernel.Proofs.UserAccessShared

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Walk SlotMap
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {i : Fin 16} {v : Addr} {m : Ram}

local macro "device_arith" : tactic => `(tactic| ((try simp only [BitVec.reduceToNat]); omega))

theorem Tables.nicRoute (h : Tables m i) (ha : (ix v 39).val = 0)
    (hb : (ix v 30).val = 2) : Route m i v := by
  have ca := (SlotSupervisor.link i).1
  have cb : Walk.control 0x1a06023 := by unfold Walk.control; decide
  have cc : Walk.control 0x1a03023 := by unfold Walk.control; decide
  have port : statusPort.toNat = 0xea600005 := rfl
  have rb (n : Ram) (hn : Tables n i) : TableRead n (link i 1) v 30 0x1a06023 := by
    apply linkRead v 30 (by decide)
    rw [show ix v 30 = 2 from Fin.ext hb]
    exact hn.tree.mmio.nic
  by_cases dir : (ix v 21).val = 320
  · have rc (n : Ram) (hn : Tables n i) : TableRead n 0x1a06023 v 21 0x1a03023 :=
      sharedRead (by decide) (by device_arith) (by decide) hn.devices.nicDir
    by_cases leaf0 : (ix v 12).val = 0
    · apply Route.deny
      intro n hf
      have hn := h.frame hf
      have rd : TableRead n 0x1a03023 v 12 0x80000000a800007b :=
        sharedRead (by decide) (by device_arith) (by decide) hn.devices.nic0
      exact sharedPath (hn.first ha) ca (rb n hn) cb (rc n hn) cc rd
        (.inr (by unfold UcWalk.leaf; decide))
    by_cases leaf1 : (ix v 12).val = 1
    · apply Route.deny
      intro n hf
      have hn := h.frame hf
      have rd : TableRead n 0x1a03023 v 12 0x80000000a800107b :=
        sharedRead (by decide) (by device_arith) (by decide) hn.devices.nic1
      exact sharedPath (hn.first ha) ca (rb n hn) cb (rc n hn) cc rd
        (.inr (by unfold UcWalk.leaf; decide))
    apply Route.miss
    intro n hf
    have hn := h.frame hf
    have x := addr_sum 0x1a03000 (8*(ix v 12).val) (by device_arith)
    simp only [BitVec.reduceToNat] at x
    have e : WordAt n (0x1a03000 + BitVec.ofNat 64 (8*(ix v 12).val)) 0 := by
      apply hn.absent.word <;> omega
    have rd : TableRead n 0x1a03023 v 12 0 :=
      sharedRead (by decide) (by device_arith) (by omega) e
    exact ⟨rootAligned _,_,hn.first ha,.inr ⟨ca,_,rb n hn,
      .inr ⟨parentOfControl cb,_,rc n hn,.inr ⟨parentOfControl cc,rd⟩⟩⟩⟩
  · apply Route.miss
    intro n hf
    have hn := h.frame hf
    have x := addr_sum 0x1a06000 (8*(ix v 21).val) (by device_arith)
    simp only [BitVec.reduceToNat] at x
    have e : WordAt n (0x1a06000 + BitVec.ofNat 64 (8*(ix v 21).val)) 0 := by
      apply hn.absent.word <;> omega
    have rc : TableRead n 0x1a06023 v 21 0 :=
      sharedRead (by decide) (by device_arith) (by omega) e
    exact ⟨rootAligned _,_,hn.first ha,.inr ⟨ca,_,rb n hn,
      .inr ⟨parentOfControl cb,_,rc,.inl rfl⟩⟩⟩

theorem Tables.uartRoute (h : Tables m i) (ha : (ix v 39).val = 0)
    (hb : (ix v 30).val = 3) : Route m i v := by
  have ca := (SlotSupervisor.link i).1
  have cb : Walk.control 0x1a07023 := by unfold Walk.control; decide
  have cc : Walk.control 0x1a08023 := by unfold Walk.control; decide
  have port : statusPort.toNat = 0xea600005 := rfl
  have rb (n : Ram) (hn : Tables n i) : TableRead n (link i 1) v 30 0x1a07023 := by
    apply linkRead v 30 (by decide)
    rw [show ix v 30 = 3 from Fin.ext hb]
    exact hn.tree.mmio.uart
  by_cases dir : (ix v 21).val = 339
  · have rc (n : Ram) (hn : Tables n i) : TableRead n 0x1a07023 v 21 0x1a08023 :=
      sharedRead (by decide) (by device_arith) (by decide) hn.devices.uartDir
    by_cases leaf0 : (ix v 12).val = 0
    · apply Route.deny
      intro n hf
      have hn := h.frame hf
      have rd : TableRead n 0x1a08023 v 12 0x80000000ea60007b :=
        sharedRead (by decide) (by device_arith) (by decide) hn.devices.uart0
      exact sharedPath (hn.first ha) ca (rb n hn) cb (rc n hn) cc rd
        (.inr (by unfold UcWalk.leaf; decide))
    apply Route.miss
    intro n hf
    have hn := h.frame hf
    have x := addr_sum 0x1a08000 (8*(ix v 12).val) (by device_arith)
    simp only [BitVec.reduceToNat] at x
    have e : WordAt n (0x1a08000 + BitVec.ofNat 64 (8*(ix v 12).val)) 0 := by
      apply hn.absent.word <;> omega
    have rd : TableRead n 0x1a08023 v 12 0 :=
      sharedRead (by decide) (by device_arith) (by omega) e
    exact ⟨rootAligned _,_,hn.first ha,.inr ⟨ca,_,rb n hn,
      .inr ⟨parentOfControl cb,_,rc n hn,.inr ⟨parentOfControl cc,rd⟩⟩⟩⟩
  · apply Route.miss
    intro n hf
    have hn := h.frame hf
    have x := addr_sum 0x1a07000 (8*(ix v 21).val) (by device_arith)
    simp only [BitVec.reduceToNat] at x
    have e : WordAt n (0x1a07000 + BitVec.ofNat 64 (8*(ix v 21).val)) 0 := by
      apply hn.absent.word <;> omega
    have rc : TableRead n 0x1a07023 v 21 0 :=
      sharedRead (by decide) (by device_arith) (by omega) e
    exact ⟨rootAligned _,_,hn.first ha,.inr ⟨ca,_,rb n hn,
      .inr ⟨parentOfControl cb,_,rc,.inl rfl⟩⟩⟩

theorem Tables.route (h : Tables m i) (v : Addr) : Route m i v := by
  by_cases ha : (ix v 39).val = 0
  · by_cases low : (ix v 30).val = 0
    · exact h.lowRoute ha low
    by_cases nic : (ix v 30).val = 2
    · exact h.nicRoute ha nic
    by_cases uart : (ix v 30).val = 3
    · exact h.uartRoute ha uart
    by_cases sm : (ix v 30).val = 4
    · exact h.smallRoute ha sm
    by_cases big : 8 ≤ (ix v 30).val ∧ (ix v 30).val < 40
    · exact h.hugeRoute ha big
    exact h.missingPointer ha low nic uart sm big
  by_cases high : (ix v 39).val = 256
  · exact h.highRoute high
  exact h.missingRoot ha high

end Kernel.Proofs.Direct.UserAccess
