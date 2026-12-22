import Kernel.Proofs.DescriptorsTables
import Kernel.Proofs.ByteFrame
import Kernel.Proofs.Certificate

namespace Kernel.Proofs.Direct.PrepNmiTss
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {a r : Ram}

private def stores (a : Ram) : Ram :=
  let a := memStore a 0x1202004 (0x1240000#64)
  let a := memStore a 0x1202024 (0x1220000#64)
  let a := memStore a 0x120202c (0x1209000#64)
  memStore a 0x1202066 (0x68#16)

private def descriptorTss (m : Ram) : Ram :=
  let m := ramWriteZeros m 0x1202000 104
  let m := ramWriteU64 m 0x1202004 0x1240000
  let m := ramWriteU64 m 0x1202024 0x1220000
  let m := ramWriteU64 m 0x120202c 0x1209000
  ramWriteU16 m 0x1202066 0x68

private theorem descriptorTss_eq (m : Ram) :
    descriptorTss m = stores (ramWriteZeros m 0x1202000 104) := by
  rfl

private theorem byte {base n : Nat} {v : UInt8} (h : Bytes r base n (fun _ => v))
    {p : Addr} (hp : Window base n p) : peek r p = some v := by
  have eq : BitVec.ofNat 64 (base + (p.toNat - base)) = p := by
    rw [Nat.add_sub_cancel' hp.1]
    simp
  have val := h (p.toNat - base) (by unfold Window at hp; omega)
  rw [eq] at val
  exact val

private theorem header (zero : Bytes a 0x1202000 104 (fun _ => 0)) (m : Ram) :
    Frame (Window 0x1202000 104) (descriptorTss m) (stores a) := by
  have blank : Frame (Window 0x1202000 104) (ramWriteZeros m 0x1202000 104) a := by
    intro p hp
    rw [writeZeros_eq,peek_put _ _ _ _ _ (by decide),byte zero hp]
    symm
    apply ite_eq_left
    exact hp
  rw [descriptorTss_eq]
  exact ((((blank.storeBoth 0x1202004 (0x1240000#64)).storeBoth
    0x1202024 (0x1220000#64)).storeBoth 0x120202c (0x1209000#64)).storeBoth 0x1202066 (0x68#16))

private theorem with_bitmap (m : Ram) (head : Frame (Window 0x1202000 104) m r)
    (io : Bytes r 0x1202068 8193 (fun _ => 0xff)) :
    Frame (Window 0x1202000 0x2069) (put m 0x1202068 8193 (fun _ => 0xff)) r := by
  intro p hp
  rw [peek_put _ _ _ _ _ (by decide)]
  split
  · rename_i inside
    exact byte io inside
  · rename_i outside
    apply head
    unfold Window at hp ⊢
    omega

theorem compare (zero : Bytes a 0x1202000 104 (fun _ => 0))
    (table : Frame (Window 0x1202000 104)
      (memStore (memStore (memStore (memStore a 0x1202004 (0x1240000#64))
        0x1202024 (0x1220000#64)) 0x120202c (0x1209000#64)) 0x1202066 (0x68#16)) r)
    (io : Bytes r 0x1202068 8193 (fun _ => 0xff)) :
    (∀ m, Frame (Window 0x1202000 0x2069) (Descriptors.tables m) r) ∧
      WordAt r 0x120202c 0x1209000 := by
  have image (m : Ram) : Frame (Window 0x1202000 0x2069)
      (put (descriptorTss m) 0x1202068 8193 (fun _ => 0xff)) r :=
    with_bitmap _ ((header zero m).trans table) io
  have full (m : Ram) : Frame (Window 0x1202000 0x2069) (Descriptors.tables m) r := by
    unfold Descriptors.tables
    exact image _
  refine ⟨full,(Descriptors.tables_installed a).ist2.frame (full a) ?_⟩
  have inside : ∀ i : Fin 8, Window 0x1202000 0x2069 (0x120202c#64 + BitVec.ofNat 64 i.val) := by
    unfold Window
    decide
  exact fun i hi => inside ⟨i,hi⟩

end Kernel.Proofs.Direct.PrepNmiTss
