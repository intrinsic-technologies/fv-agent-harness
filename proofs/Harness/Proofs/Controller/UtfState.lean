import Harness.Spec.Controller.UtfScalar
import Harness.Proofs.Controller.UtfCode
import Harness.Proofs.Broker.InitRoom
import Harness.Proofs.Broker.Decode
import Harness.Proofs.Broker.Context

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace UTF8
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ch y₀ b₀ : UInt8} {ys rest tail : Bytes}

def Fixed (s t : X86.State σ) := Keep s t [0,1,2,5,6,7,8,9]

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Fixed.refl (s : X86.State σ) : Fixed s s := fun _ _ => rfl

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Fixed.same (h : Fixed s t) (e : gpr u = gpr t) : Fixed s u :=
  fun j free => by rw [e]; exact h j free

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Fixed.write (h : Fixed s t) {r : Reg}
    (e : gpr u = setReg (gpr t) r v) (ok : r ∈ ([0,1,2,5,6,7,8,9] : List Reg) := by decide) :
    Fixed s u := by
  intro j free
  have ne : j ≠ r := fun eq => free (eq.symm ▸ ok)
  rw [e]; simp only [setReg,ne,↓reduceIte]
  exact h j free

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Fixed.then (h : Fixed s t) (j : Fixed t u) : Fixed s u :=
  fun r ok => (j r ok).trans (h r ok)

theorem sameBytes (src : ByteSource s x raw) (h : t.external = s.external) :
    ByteSource t x raw :=
  ⟨fun i hi => (Binary.Change.still (lo := 0) (hi := 0) h).read (src.read i hi),
    by rw [h]; exact src.data⟩

structure Scan (s : X86.State σ) (bs : Bytes) : Prop where
  acc : gpr s 0 = 1
  len : dword s 6 = word32 bs.length
  size : bs.length < 2^32
  src : ByteSource s (gpr s 7) bs

theorem Scan.move (r : Scan s raw) (m : t.external = s.external)
    (ax : gpr t 0 = gpr s 0) (len : dword t 6 = dword s 6) (x : gpr t 7 = gpr s 7) :
    Scan t raw := ⟨ax.trans r.acc,len.trans r.len,r.size,x.symm ▸ sameBytes r.src m⟩

theorem readAt (src : ByteSource s (gpr s 7) (ch :: raw)) :
    DataReadable s (gpr s 7 + 0) 1 := src.read 0 (by simp)

theorem firstByte (src : ByteSource s (gpr s 7) (ch :: raw)) :
    memLoad s.external (gpr s 7 + 0) 8 = ch.toBitVec :=
  resident8 src.data 0 (by simp)

theorem advance (src : ByteSource s (gpr s 7) (ch :: raw))
    (m : t.external = s.external) (e : gpr t 7 = gpr s 7 + 1) :
    ByteSource t (gpr t 7) raw := by
  rw [e]
  exact sameBytes (src.cut (d := [ch]) (raw := raw)) m

omit [Bindings] in
theorem byteWord (ch : UInt8) : ch.toBitVec.setWidth 64 = word ch.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,word,BitVec.toNat_ofNat]; rfl

omit [Bindings] in
theorem byte32 (ch : UInt8) : (ch.toBitVec.setWidth 64).setWidth 32 = word32 ch.toNat := by
  rw [byteWord,shrink32 (by have := ch.toNat_lt; omega)]

omit [Bindings] in
theorem nonzero {i : Nat} (p : 0 < i) (small : i < 2^32) : (word32 i == 0) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro eq
  have h := natWord32 small
  rw [eq] at h
  exact (Nat.ne_of_gt p) h.symm

omit [Bindings] in
theorem byteNonzero (h : ch ≠ 0) : (word32 ch.toNat == 0) = false := by
  have := ch.toNat_lt
  apply nonzero _ (by omega)
  exact Nat.pos_of_ne_zero (fun e => h (UInt8.toNat_inj.1 e))

omit [Bindings] in
theorem lower {i j : Nat} (h : j ≤ i) (small : j < 2^32) :
    word32 i - word32 j = word32 (i-j) := by
  exact BitVec.ofNat_sub_ofNat_of_le i j small h

omit [Bindings] in
theorem decrease (n : Nat) :
    word32 (n+1) - 1 = word32 n := by
  rw [word32, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

omit [Bindings] in
theorem masked (h : Continuation ch) :
    ch.toBitVec &&& 0xc0 = 0x80 := by
  have all : ∀ i : Fin 64, BitVec.ofNat 8 (128+i.val) &&& 0xc0 = 0x80 := by decide +kernel
  unfold Continuation at h
  have e : ch.toBitVec = BitVec.ofNat 8 (128 + (ch.toNat - 128)) := by
    rw [Nat.add_sub_of_le h.1]
    apply BitVec.eq_of_toNat_eq
    exact (Nat.mod_eq_of_lt ch.toNat_lt).symm
  rw [e]
  exact all ⟨ch.toNat - 128,by omega⟩

end UTF8

end JobChannel.Controller
