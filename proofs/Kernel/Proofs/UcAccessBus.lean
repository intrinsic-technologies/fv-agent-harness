import Kernel.Proofs.BusMemoryWords

namespace Kernel.Proofs.Direct.UcWalk

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {n : Nat}

theorem bar_store (m : Uart.Bus) (a : Addr) (v : BitVec n) (hi : a.toNat + n / 8 ≤ 0xa8002000) :
    memStore m a v = {m with
      ram := memStore m.ram a v
      storesRev := (BusMemory.entries a v).reverse ++ m.storesRev} := by
  have quiet := BusMemory.writes m a v (by
    intro i bound inside
    have base : Uart.page.base.toNat = 0xea600000 := rfl
    have lo := inside.1
    rw [addr_sum _ _ (by omega)] at lo
    omega)
  rw [← bus_store_ram m a v, ← BusMemory.status m a v, ← quiet, ← BusMemory.stores m a v]

theorem status_load (m : Uart.Bus) (present : (peek m.ram statusPort).isSome) :
    memLoad m statusPort 8 = m.status.toBitVec := by
  have byte : memLoad m statusPort 8 = (memByte m statusPort).toBitVec := by simp [memLoad]
  rw [byte, memByte, bus_status m present]
  rfl

end Kernel.Proofs.Direct.UcWalk
