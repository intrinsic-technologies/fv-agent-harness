import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive Side where
  | hop
  | nic

namespace Side
def base : Side → Nat | hop => 0 | nic => 6
def init : Side → Addr | hop => 0x20653e | nic => 0x206581
def head : Side → Addr | hop => 0x206550 | nic => 0x206590
def body : Side → Addr | hop => 0x206556 | nic => 0x206596
def miss : Side → Addr | hop => 0x20656a | nic => 0x2065aa
def finish : Side → Addr | hop => 0x206574 | nic => 0x2065b7
def extra : Side → Nat | hop => 2 | nic => 3
def index : Side → Nat → Addr | hop, n => bump n - 1 | nic, n => bump n
def offset (s : Side) (n : Nat) := s.base + (n+1)

theorem plusOne (n : Nat) : bump (n+1) = bump n + 1 := (bump_next n).symm

theorem succ (s : Side) (n : Nat) : s.index (n+1) = s.index n + 1 := by
  cases s <;> simp only [index,plusOne]
  · rw [BitVec.add_sub_cancel,BitVec.sub_add_cancel]

theorem fit (s : Side) {n : Nat} (h : n < 5) : s.offset n < 12 := by
  cases s <;> simp only [offset,base] <;> omega

theorem hopIndex {n : Nat} (h : n ≤ 5) : (hop.index n = 4) ↔ n = 5 := by
  rw [index,BitVec.sub_eq_iff_eq_add]
  change bump n = 5 ↔ _
  rw [← BitVec.toNat_inj,bump,addr_nat (by omega)]
  rfl

theorem nicIndex {n : Nat} (h : n ≤ 5) : (nic.index n = 5) ↔ n = 5 := by
  rw [index,← BitVec.toNat_inj,bump,addr_nat (by omega)]
  rfl
end Side

structure Moved (x : View) (pc : Addr) (y : View) : Prop where
  atPc : y.pc = pc
  keep : KeepsRegs [0,1,8] x.regs y.regs
  ram : y.ram = x.ram

variable {x y : View} {s : Side} {n : Nat}

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
