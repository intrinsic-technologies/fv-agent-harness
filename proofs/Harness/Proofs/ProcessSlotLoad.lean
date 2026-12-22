import Harness.Proofs.ProcessSlotEffect
import X86Proofs.Instructions.MovLoad.Triple

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86Proofs

variable {σ τ : Type} [PhysicalMemory σ] [PhysicalMemory τ] {known : Nat → Bool}
  {s : X86.State σ} {u : X86.State τ}

theorem RegAgree.reg64 (h : RegAgree known s u) (r : BitVec 4) :
    AddrMode.reg64 r s = AddrMode.reg64 r u := by
  have g := h.gpr ⟨r.toNat,r.isLt⟩
  unfold AddrMode.reg64 Operand.read
  have e : (r.setWidth 5).toNat = r.toNat := by
    simp only [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le r.isLt (by decide))
  simp only [gprIndex, Fin.getElem_fin, e]
  rw [g]

theorem RegAgree.addr (h : RegAgree known s u) (am : AddrMode) (next : BitVec 64) :
    am.addr s next = am.addr u next := by
  cases am with
  | base b d => simp only [AddrMode.addr, h.reg64]
  | sib b i sc d =>
    cases i with
    | none => simp only [AddrMode.addr, h.reg64]
    | some i => simp only [AddrMode.addr, h.reg64]
  | rip d => rfl
  | abs i sc d =>
    cases i with
    | none => rfl
    | some i => simp only [AddrMode.addr, h.reg64]

private theorem foldl_congr {α β : Type} (f g : β → α → β) :
    ∀ (l : List α) (init : β), (∀ x ∈ l, ∀ acc, f acc x = g acc x) →
      l.foldl f init = l.foldl g init
  | [], _, _ => rfl
  | x :: xs, init, h => by
    simp only [List.foldl_cons]
    rw [h x List.mem_cons_self init]
    exact foldl_congr f g xs _ (fun y hy acc => h y (List.mem_cons_of_mem x hy) acc)

theorem memLoad_congr {m : σ} {m' : τ} {a : BitVec 64} {n : Nat}
    (same : ∀ i < n / 8, PhysicalMemory.read m (a + BitVec.ofNat 64 i) =
      PhysicalMemory.read m' (a + BitVec.ofNat 64 i)) :
    memLoad m a n = memLoad m' a n := by
  unfold memLoad memByte
  apply foldl_congr
  intro i hi acc
  rw [same i (List.mem_range.mp hi)]

theorem RegAgree.movLoad (h : RegAgree known s u) (p : BitVec 64) (dst : BitVec 5) (am : AddrMode)
    (bytes : ∀ i < 8,
      PhysicalMemory.read s.external (am.addr s (p + BitVec.ofNat 64 (movLoadLen am)) +
        BitVec.ofNat 64 i) =
      PhysicalMemory.read u.external (am.addr s (p + BitVec.ofNat 64 (movLoadLen am)) +
        BitVec.ofNat 64 i)) :
    movR64M64Effect p dst am s = movR64M64Effect p dst am u := by
  unfold movR64M64Effect
  have load := memLoad_congr (n := 64) bytes
  have addr := h.addr am (p + BitVec.ofNat 64 (movLoadLen am))
  simp only [Operand.read]
  rw [load,addr]

end Harness.Proofs.ProcessSlotTransport
