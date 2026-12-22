import Kernel.Proofs.BusRead
import X86Proofs.Step.MemoryLayout

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec
set_option autoImplicit false

theorem bus_present (m : Uart.Bus) (a : Addr) :
    (PhysicalMemory.read m a).isSome = (peek m.ram a).isSome := by
  change (if a == statusPort then (peek m.ram a).map (fun _ => m.status)
    else peek m.ram a).isSome = _
  split <;> simp

theorem bus_grows (m : Uart.Bus) (a : Addr) (b : UInt8) (p : Addr)
    (h : (peek m.ram p).isSome) : (peek (PhysicalMemory.write m a b).ram p).isSome := by
  rw [(bus_put m a b).1,peek_write]
  split
  · rfl
  · exact h

theorem bus_away (m : Uart.Bus) (a : Addr) (b : UInt8) (p : Addr) (hp : p ≠ a) :
    PhysicalMemory.read (PhysicalMemory.write m a b) p = PhysicalMemory.read m p := by
  let f (r : Ram) (v : UInt8) := if p == statusPort then (peek r p).map (fun _ => v) else peek r p
  change f (PhysicalMemory.write m a b).ram (PhysicalMemory.write m a b).status = f m.ram m.status
  rw [(bus_put m a b).1,(bus_put m a b).2.1]
  unfold f
  rw [peek_write,ite_eq_right (Ne.symm hp)]

instance : MemoryLayout Uart.Bus where
  limit := 2^30
  limit_le := by decide
  limit_room := by decide
  CodeByte m a b := 0x100000 ≤ a.toNat ∧ peek m.ram a = some b
  write_present m a p b h := by
    rw [bus_present] at h ⊢
    exact bus_grows m a b p h
  Cell := Addr
  cellByte m c := peek m.ram c
  Touches _ addresses c := addresses c
  Grows m n := ∀ p, (peek m.ram p).isSome → (peek n.ram p).isSome
  grows_refl _ _ h := h
  grows_trans h g p x := g p (h p x)
  touches_of_grows _ _ _ h := h
  touches_mono h ht := h _ ht
  grows_write := bus_grows
  cellByte_write m a b p h := by
    rw [(bus_put m a b).1,peek_write,ite_eq_right (Ne.symm h)]
  touches_empty h := h
  codeByte_of_cells _ h hb := ⟨hb.1,(h _ rfl).trans hb.2⟩

@[simp] theorem bus_limit : memoryLimit Uart.Bus = 2^30 := rfl

end Kernel.Proofs.Direct
