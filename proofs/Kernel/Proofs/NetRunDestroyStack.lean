import Kernel.Proofs.NetRunDestroy
import X86Proofs.Step.Memory

namespace Kernel.Proofs.Direct.NetRun.Destroy

open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Patch where
  off : Nat
  bits : Nat
  value : BitVec bits

def Patch.fits (p : Patch) : Bool := p.off + p.bits / 8 ≤ 64

def Patch.write (a : Addr) (p : Patch) (m : Ram) : Ram :=
  memStore m (a + BitVec.ofNat 64 p.off) p.value

def Patch.lookup (i : Nat) (p : Patch) (old : Option UInt8) : Option UInt8 :=
  if p.off ≤ i ∧ i < p.off + p.bits / 8 then some (storedByte p.value (i - p.off))
  else old

theorem Patch.read (m : Ram) (a : Addr) (p : Patch) (valid : p.fits)
    (i : Nat) (hi : i < 64) :
    peek (p.write a m) (a + BitVec.ofNat 64 i) =
      p.lookup i (peek m (a + BitVec.ofNat 64 i)) := by
  have fit : p.off + p.bits / 8 ≤ 64 := of_decide_eq_true valid
  unfold write lookup
  split
  · have eq : a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 p.off +
        BitVec.ofNat 64 (i - p.off) := by
      rw [BitVec.add_assoc,← BitVec.ofNat_add,show p.off + (i - p.off) = i by omega]
    rw [eq]
    exact memStore_getElem?_self_of_le _ _ _ (by omega) _ (by omega)
  · apply memStore_getElem?_of_ne
    intro j hj eq
    rw [BitVec.add_assoc,← BitVec.ofNat_add,BitVec.add_right_inj,addr_eq,
      addr_nat (by omega),addr_nat (by omega)] at eq
    omega

def patches : DestroyCommand → List Patch
  | .sq =>
    [⟨4,32,0x200000⟩,⟨2,8,2⟩,⟨8,64,0⟩,⟨16,64,0⟩,⟨24,64,0⟩,⟨32,64,0⟩,
     ⟨40,64,0⟩,⟨48,64,0⟩,⟨56,64,0⟩,⟨0,64,0⟩]
  | .cq =>
    [⟨2,8,4⟩,⟨0,16,0⟩,⟨3,64,0⟩,⟨11,64,0⟩,⟨19,64,0⟩,⟨27,64,0⟩,
     ⟨35,64,0⟩,⟨43,64,0⟩,⟨51,64,0⟩,⟨56,64,0⟩]

def prepared (c : DestroyCommand) (a : Addr) (m : Ram) : Ram :=
  (patches c).foldr (Patch.write a) m

def initialByte (c : DestroyCommand) (i : Nat) : UInt8 :=
  if i = 2 then (if c == .sq then 2 else 4)
  else if i = 6 ∧ c = .sq then 0x20 else 0

private theorem read_patches (m : Ram) (a : Addr) (i : Nat) (hi : i < 64)
    (ps : List Patch) (valid : ps.all Patch.fits) :
    peek (ps.foldr (Patch.write a) m) (a + BitVec.ofNat 64 i) =
      (match ps.foldr (Patch.lookup i) none with
       | none => peek m (a + BitVec.ofNat 64 i)
       | some v => some v) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at valid
    rw [List.foldr_cons,List.foldr_cons,Patch.read _ _ p valid.1 i hi,ih valid.2]
    unfold Patch.lookup
    split <;> rfl

theorem patches_valid (c : DestroyCommand) : (patches c).all Patch.fits := by
  cases c <;> decide

theorem patches_complete (c : DestroyCommand) :
    ∀ i : Fin 64, (patches c).foldr (Patch.lookup i.val) none = some (initialByte c i.val) := by
  cases c <;> decide +kernel

theorem prepared_bytes (m : Ram) (a : Addr) (c : DestroyCommand) (i : Nat) (hi : i < 64) :
    peek (prepared c a m) (a + BitVec.ofNat 64 i) = some (initialByte c i) := by
  unfold prepared
  rw [read_patches m a i hi _ (patches_valid c),patches_complete c ⟨i,hi⟩]

def publishedByte (c : DestroyCommand) (src : Nat → UInt8) (i : Nat) : UInt8 :=
  if i = 0 then c.index.toUInt8
  else if i = 1 then 0
  else if i = 3 then src i ||| 1
  else src i

theorem encoded (c : DestroyCommand) (i : Nat) :
    publishedByte c (initialByte c) i = byte c i := by
  by_cases hi : i < 8
  · have cases8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    cases c <;> rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [publishedByte,initialByte,byte,ite_eq_right hi,
      ite_eq_right (show i ≠ 0 by omega),ite_eq_right (show i ≠ 1 by omega),
      ite_eq_right (show i ≠ 2 by omega),ite_eq_right (show i ≠ 3 by omega),
      ite_eq_right (show ¬(i = 6 ∧ c = .sq) by omega)]

theorem Bytes.of_copy {m : Ram} {data : ByteArray} {c : DestroyCommand}
    (aq : ∀ i < 64, peek m (BitVec.ofNat 64 (0x1601000 + c.index * 64 + i)) = some data[i]!)
    (copy : ∀ i < 64, data[i]! = publishedByte c (initialByte c) i) : Bytes c m := by
  intro i hi
  exact (aq i hi).trans (congrArg some ((copy i hi).trans (encoded c i)))

end Kernel.Proofs.Direct.NetRun.Destroy
