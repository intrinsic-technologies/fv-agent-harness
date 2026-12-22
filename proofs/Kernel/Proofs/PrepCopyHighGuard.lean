import Kernel.Proofs.BusMemoryHigh
import Kernel.Proofs.DirectBytes

namespace Kernel.Proofs.Direct.PrepCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def HighStore (m : Ram) (a : Addr) (n : Nat) : Prop :=
  BusMemory.High a (a-0xffff800000000000) n ∧
    ∀ i, i < n → (peek m (a-0xffff800000000000 + BitVec.ofNat 64 i)).isSome

variable {m r : Ram} {a p : Addr} {n : Nat}

theorem high_physical (path : BusMemory.High a p n) : a - 0xffff800000000000 = p := by
  have off := path.offset
  have c : (0xffff800000000000 : Addr).toNat = 0xffff800000000000 := rfl
  rw [addr_eq,BitVec.toNat_sub_of_le (by rw [BitVec.le_def,c]; omega),c]
  omega

theorem HighStore.of_high (path : BusMemory.High a p n)
    (bytes : ∀ i, i < n → (peek m (p + BitVec.ofNat 64 i)).isSome) : HighStore m a n := by
  unfold HighStore
  rw [high_physical path]
  exact ⟨path,bytes⟩

theorem HighStore.sub (h : HighStore m a n) (i k : Nat) (fit : i+k ≤ n) :
    HighStore m (a + BitVec.ofNat 64 i) k := by
  apply of_high (h.1.sub i k fit)
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.2 (i+j) (by omega)

theorem HighStore.transfer (h : HighStore m a n)
    (pres : ∀ p, (peek m p).isSome → (peek r p).isSome) : HighStore r a n :=
  ⟨h.1,fun i hi => pres _ (h.2 i hi)⟩

namespace Form

def storeHigh8X (rex : UInt8) (reg : BitVec 3) (am : AddrMode) : Direct.Form where
  bytes := rex :: 0x88 :: am.modrm reg :: am.tail
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := HighStore x.ram (x.ea am (3+am.tail.length)) 1
  eval x _ :=
    let k := 3+am.tail.length
    let addr := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,
      .store (addr-0xffff800000000000) ((x.reg (Direct.Form.operandReg rex reg)).setWidth 8)⟩

end Form

end Kernel.Proofs.Direct.PrepCert
