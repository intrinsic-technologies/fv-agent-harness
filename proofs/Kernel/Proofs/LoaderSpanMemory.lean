import X86Proofs.Step.Memory
import Kernel.Proofs.Read
import Kernel.Proofs.Write
import Kernel.Spec.GrubBoot.Loader

namespace Kernel.Proofs.Direct.LoaderSpan

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {m r : Ram} {a p : Addr} {bytes : ByteArray} {s : PhysRange} {n : Nat}

theorem member (fits : a.toNat + n ≤ 2^64) {i : Nat} (hi : i < n) :
    (PhysRange.mk a n).contains (a + BitVec.ofNat 64 i) := by
  change a.toNat ≤ _ ∧ _ < a.toNat + n
  rw [addr_sum _ _ (by omega)]
  omega

theorem offset (h : (PhysRange.mk a n).contains p) :
    ∃ i < n, p = a + BitVec.ofNat 64 i := by
  change a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n at h
  refine ⟨p.toNat - a.toNat, by omega, ?_⟩
  have := p.isLt
  rw [addr_eq, addr_sum _ _ (by omega)]
  omega

theorem backed_frame (h : Backed m s) (hf : Frame s.contains m r) : Backed r s := by
  intro p hp
  change (peek r p).isSome
  rw [hf p hp]
  exact h p hp

theorem backed_store (h : Backed m s) (a : Addr) (v : BitVec n) :
    Backed (memStore m a v) s :=
  fun p hp => memStore_isSome m a v p (h p hp)

theorem read_data (m : Ram) (a : Addr) (n : Nat) :
    (ramReadBytes m a n).data.toList =
      (List.range n).map (fun i => ramReadByte m (a + BitVec.ofNat 64 i)) := by
  have fold (f : Nat → UInt8) (l : List Nat) (b : ByteArray) :
      (l.foldl (fun x i => x.push (f i)) b).data.toList = b.data.toList ++ l.map f := by
    induction l generalizing b with
    | nil => simp
    | cons i l ih =>
      rw [List.foldl_cons, ih, ByteArray.data_push, Array.toList_push, List.append_assoc]
      rfl
  rw [read_slice, slice, fold]
  rfl

theorem read_get (read : ramReadBytes m a bytes.size = bytes) (i : Nat) (hi : i < bytes.size) :
    ramReadByte m (a + BitVec.ofNat 64 i) = bytes[i] := by
  have e := read_data m a bytes.size
  rw [read] at e
  have h := congrArg (fun l : List UInt8 => l[i]?) e
  have hi' : i < bytes.data.toList.length := by rw [Array.length_toList]; exact hi
  change bytes.data.toList[i]? = ((List.range bytes.size).map _)[i]? at h
  rw [List.getElem?_eq_getElem hi', List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_range]; exact hi), List.getElem_range,
    Option.map_some, Array.getElem_toList] at h
  exact (Option.some.inj h).symm

structure Contents (m : Ram) (a : Addr) (bytes : ByteArray) : Prop where
  fits : a.toNat + bytes.size ≤ 2^64
  backed : Backed m ⟨a,bytes.size⟩
  read : ramReadBytes m a bytes.size = bytes
  byte : ∀ i, ∀ hi : i < bytes.size, peek m (a + BitVec.ofNat 64 i) = some bytes[i]

theorem Contents.of_read (fits : a.toNat + bytes.size ≤ 2^64)
    (backed : Backed m ⟨a,bytes.size⟩) (read : ramReadBytes m a bytes.size = bytes) :
    Contents m a bytes := by
  refine ⟨fits, backed, read, ?_⟩
  intro i hi
  have val := read_get read i hi
  change (peek m _).getD 0 = _ at val
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (backed _ (member fits hi))
  change peek m (a + BitVec.ofNat 64 i) = some v at hv
  rw [hv] at val ⊢
  exact congrArg some val

theorem Contents.of_bytes (fits : a.toNat + bytes.size ≤ 2^64)
    (byte : ∀ i, ∀ hi : i < bytes.size, peek m (a + BitVec.ofNat 64 i) = some bytes[i]) :
    Contents m a bytes := by
  refine ⟨fits, ?_, ?_, byte⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := offset hp
    change (peek m (a + BitVec.ofNat 64 i)).isSome
    rw [byte i hi]
    rfl
  · apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [read_data]
    apply List.ext_getElem
    · rw [List.length_map, List.length_range, Array.length_toList]
      rfl
    · intro i hi _
      rw [List.length_map, List.length_range] at hi
      rw [List.getElem_map, List.getElem_range, Array.getElem_toList]
      change (peek m _).getD 0 = _
      rw [byte i hi]
      rfl

theorem Contents.frame (h : Contents m a bytes) (hf : Frame (PhysRange.mk a bytes.size).contains m r) :
    Contents r a bytes :=
  .of_read h.fits (backed_frame h.backed hf)
    ((hf.read_slice a _ (fun _ hi => member h.fits hi)).trans h.read)

theorem written (m : Ram) (a : Addr) (bytes : ByteArray) (fits : a.toNat + bytes.size ≤ 2^64) :
    Contents (ramWriteBytes m a bytes) a bytes := by
  apply Contents.of_bytes fits
  intro i hi
  rw [writeBytes_eq, peek_put _ _ _ _ _ fits, addr_sum _ _ (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]
  simp [ByteArray.get!, hi]
  rfl

theorem Contents.copy (h : Contents m a bytes) (r : Ram) (p : Addr)
    (fits : p.toNat + bytes.size ≤ 2^64) :
    Contents (ramWriteBytes r p (ramReadBytes m a bytes.size)) p bytes := by
  rw [h.read]
  exact written r p bytes fits

end Kernel.Proofs.Direct.LoaderSpan
