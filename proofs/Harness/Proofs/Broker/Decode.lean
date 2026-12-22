import Harness.Proofs.Broker.Code
import Harness.Proofs.Transfer.Memory
import Harness.Spec.Channel.Harness.Execution
import Harness.Spec.Channel.Padded.Advantage

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

section
omit [Bindings] translation events [MemoryModel σ]

variable {m : σ} {a : Word} {xs : Bytes}

theorem resident8 (h : Resident m a xs) (i : Nat) (hi : i < xs.length) :
    memLoad m (bump a i) 8 = xs[i].toBitVec := by
  have f := h i hi
  let x := bump a i
  change (0#8 ||| BitVec.ofNat 8 (memByte m (x + 0)).toNat <<< (0:Nat)) = _
  rw [show x + 0 = x by simp,memByte]
  unfold x
  rw [f]
  simp only [Option.getD_some, BitVec.shiftLeft_zero,BitVec.zero_or]
  exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt xs[i].toNat_lt)

private theorem combine (v : Word32) (b : UInt8) (k : Nat)
    (small : v.toNat < 2^k) (room : k ≤ 24) :
    (v ||| BitVec.ofNat 32 b.toNat <<< k).toNat = v.toNat + b.toNat * 2^k := by
  have fit : b.toNat < 256 := b.toNat_lt
  have lim : 2^k ≤ 2^24 := Nat.pow_le_pow_right (by decide) room
  have ok : b.toNat <<< k < 2^32 := by
    rw [Nat.shiftLeft_eq]
    have := Nat.mul_le_mul_left b.toNat lim
    omega
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show b.toNat < 2^32 by omega),Nat.mod_eq_of_lt ok,
    Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt small,Nat.shiftLeft_eq,Nat.add_comm]

theorem word32 (m : σ) (a : Word) :
    (memLoad m a 32).toNat = read32 (memByte m a) (memByte m (a+1))
      (memByte m (a+2)) (memByte m (a+3)) := by
  let x := memByte m a
  let y := memByte m (a+1)
  let z := memByte m (a+2)
  let w := memByte m (a+3)
  let l := BitVec.ofNat 32 x.toNat
  let p := l ||| BitVec.ofNat 32 y.toNat <<< 8
  let q := p ||| BitVec.ofNat 32 z.toNat <<< 16
  have ax : l.toNat = x.toNat := Nat.mod_eq_of_lt (by have := x.toNat_lt; omega)
  have ap : p.toNat = x.toNat + y.toNat * 256 := by
    unfold p
    rw [combine _ _ _ (by rw [ax]; exact x.toNat_lt) (by decide),ax]
  have aq : q.toNat = x.toNat + y.toNat * 256 + z.toNat * 65536 := by
    unfold q
    rw [combine _ _ _ (by have := x.toNat_lt; have := y.toNat_lt; omega) (by decide),ap]
  change (0#32 ||| BitVec.ofNat 32 (memByte m (a+0)).toNat <<< (0:Nat) |||
    BitVec.ofNat 32 y.toNat <<< (8:Nat) ||| BitVec.ofNat 32 z.toNat <<< (16:Nat) |||
    BitVec.ofNat 32 w.toNat <<< (24:Nat)).toNat = _
  rw [show a + 0 = a by simp, BitVec.shiftLeft_zero,BitVec.zero_or]
  change (q ||| BitVec.ofNat 32 w.toNat <<< (24:Nat)).toNat = read32 x y z w
  rw [combine _ _ _ (by
    have := x.toNat_lt; have := y.toNat_lt; have := z.toNat_lt; omega) (by decide),aq]
  rfl

theorem resident32 {x y z w : UInt8} (h : Resident m a (x::y::z::w::xs)) :
    (memLoad m a 32).toNat = read32 x y z w := by
  have byte (i : Nat) (hi : i < (x::y::z::w::xs).length) :
      memByte m (bump a i) = (x::y::z::w::xs)[i] := by rw [memByte,h i hi]; rfl
  have first := byte 0 (by simp)
  rw [bump_zero] at first
  rw [word32,first]
  have b : memByte m (a+1) = y := byte 1 (by simp)
  have c : memByte m (a+2) = z := byte 2 (by simp)
  have d : memByte m (a+3) = w := byte 3 (by simp)
  rw [b,c,d]
  rfl

end

end Binary

end JobChannel.Broker.Linked
