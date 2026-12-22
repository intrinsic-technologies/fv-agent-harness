import Kernel.Proofs.Fill

namespace Kernel.Proofs.Direct.Ramfs
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

structure Root (m : Ram) : Prop where
  id : memLoad m 0x222ae0 64 = 1
  size : memLoad m 0x222ae8 64 = 0
  modeUid : memLoad m 0x222af0 64 = 0x41ed
  links : memLoad m 0x222af8 64 = 0x100000000
  tail : Bytes m 0x222b00 0x2048 (fun _ => 0)

variable {m n : Ram}

private theorem loadZeroBytes {a count : Nat} (h : Bytes m a count (fun _ => 0))
    (off bits : Nat) (hi : off + bits / 8 ≤ count) (whole : bits % 8 = 0) :
    memLoad m (BitVec.ofNat 64 (a + off)) bits = 0 := by
  apply memLoad_eq_of_memByte whole
  intro i hi'
  rw [← BitVec.ofNat_add, Nat.add_assoc]
  have byte : memByte m (BitVec.ofNat 64 (a + (off+i))) = 0 :=
    congrArg (fun v : Option UInt8 => v.getD 0) (h (off+i) (by omega))
  rw [byte]
  simp [storedByte]

private theorem readDword {a : Addr} {w : BitVec 64} (read : memLoad m a 64 = w)
    (off : Nat) (v : BitVec 32) (bound : off ≤ 4)
    (part : ∀ i : Fin 4, storedByte w (off+i.val) = storedByte v i.val) :
    memLoad m (a + BitVec.ofNat 64 off) 32 = v := by
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  rw [BitVec.add_assoc,← BitVec.ofNat_add,← storedByte_memLoad m a (n := 64) (off+i)
    (by omega),read]
  exact part ⟨i,hi⟩

theorem Root.mode (h : Root m) : memLoad m 0x222af0 32 = 0x41ed :=
  readDword h.modeUid 0 0x41ed (by decide) (by decide +kernel)

theorem Root.uid (h : Root m) : memLoad m 0x222af4 32 = 0 :=
  readDword h.modeUid 4 0 (by decide) (by decide +kernel)

theorem Root.parent (h : Root m) : memLoad m 0x222af8 32 = 0 :=
  readDword h.links 0 0 (by decide) (by decide +kernel)

theorem Root.ptr (h : Root m) (j : Nat) (hj : j < 2048) :
    memLoad m (BitVec.ofNat 64 (0x222b48 + 4*j)) 32 = 0 := by
  have loaded := loadZeroBytes h.tail (72 + 4*j) 32 (by omega) (by decide)
  rw [← Nat.add_assoc] at loaded
  exact loaded

theorem Root.frame (h : Root m) (f : Frame (Window 0x222ae0 0x2068) m n) : Root n := by
  have keep (a : Addr) (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x224b48) :
      memLoad n a 64 = memLoad m a 64 := by
    apply f.load
    change Inside _ _ 8
    unfold Inside Window
    exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
  refine ⟨(keep _ (by decide) (by decide)).trans h.id,
    (keep _ (by decide) (by decide)).trans h.size,
    (keep _ (by decide) (by decide)).trans h.modeUid,
    (keep _ (by decide) (by decide)).trans h.links,h.tail.frame f (by decide) ?_⟩
  intro p hp
  unfold Window at *
  omega

def rootStores (m : Ram) : Ram :=
  memStore (memStore (memStore m 0x222ae0 1#64) 0x222af0 0x41ed#64)
    0x222af8 0x100000000#64

theorem rootStores_frame (m : Ram) :
    Frame (fun p => ¬ Window 0x222ae0 32 p) m (rootStores m) := by
  direct_frame [rootStores]

theorem rootStores_ready (h : Bytes m 0x222ae0 0x2068 (fun _ => 0)) :
    Root (rootStores m) := by
  have size : memLoad m 0x222ae8 64 = 0 := loadZeroBytes h 8 64 (by decide) (by decide)
  have tail : Bytes m 0x222b00 0x2048 (fun _ => 0) := by
    intro i hi
    have h' := h (32+i) (by omega)
    rw [← Nat.add_assoc] at h'
    exact h'
  refine ⟨?_,?_,?_,?_,tail.frame (rootStores_frame m) (by decide) ?_⟩
  · direct_readback [rootStores]
  · direct_readback [rootStores]
    exact size
  · direct_readback [rootStores]
  · direct_readback [rootStores]
  · intro p hp
    unfold Window at *
    omega

end Kernel.Proofs.Direct.Ramfs
