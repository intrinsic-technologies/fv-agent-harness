import Kernel.Proofs.UserCopyRunBuffers
import Kernel.Proofs.UserCopyRunIteration

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def ptr (wr : Bool) (a b : Addr) (j : Nat) := vaOf wr a b + bump j

variable {m r t : Ram} {i : Fin 16} {wr : Bool} {va len p k q s a : Addr} {j n : Nat}
variable {P D : Addr → Prop} {J : Addr → UInt8 → Prop} {y : View}

theorem selected (wr : Bool) (va k : Addr) (j : Nat) :
    vaOf wr (ptr wr va k j) (ptr wr k va j) = va+bump j := by cases wr <;> rfl

theorem taken (wr : Bool) (va k len : Addr) (j : Nat) :
    count wr (ptr wr va k j) (ptr wr k va j) (len-bump j) = amount va len j := by
  rw [count,selected]; rfl

theorem Piece.transfer (c : Piece m i va len j (amount va len j) p)
    (b : Buffers HighCert.Writable D wr i k q len s m)
    (now : Buffers HighCert.Writable D wr i k q len s y.ram)
    (low : (s-16).toNat + 96 ≤ 2^32) (fr : Frame (saved wr i q len s) m y.ram)
    (record : ∀ a v, journal wr m i va q len.toNat a v → J a v) :
    Transfer D J wr s (ptr wr va k j) (ptr wr k va j) (len-bump j) p
      (vaOf wr p (q+bump j)) (vaOf wr (q+bump j) p) y := by
  have log := c.log b low fr record
  have kernel := now.kernel.sub j _ c.fit
  have other := b.stableSub c.fit
  obtain ⟨spill,apart⟩ := b.separate c
  have hi := HighCopy.slot i c.bounds.1 c.bounds.2
  have stack : Separate (s-16) 16 p (amount va len j) := by
    have := c.high
    have := hi.hi
    unfold Separate
    omega
  constructor <;> rw [taken]
  · cases wr
    · exact HighCopy.slot_region c.bounds.1 c.bounds.2 now.backed
    · exact kernel
  · cases wr
    · exact kernel
    · exact HighCopy.slot_region c.bounds.1 c.bounds.2 now.backed
  · cases wr
    · exact stack
    · exact spill
  · cases wr
    · exact spill
    · exact stack
  · cases wr
    · exact ⟨apart.2.1,apart.1,apart.2.2.symm⟩
    · exact apart
  · cases wr
    · exact HighCopy.high_stable hi
    · exact other
  · cases wr
    · exact other
    · exact HighCopy.high_stable hi
  · exact log

theorem Piece.sourceByte (c : Piece m i va len j n p) (b : Buffers P D wr i k q len s m)
    (low : (s-16).toNat + 96 ≤ 2^32) (fr : Frame (saved wr i q len s) m r)
    {l : Nat} (hl : l < n) :
    some ((peek r (vaOf wr (q+bump j) p + bump l)).getD 0) =
      peek m (vaOf wr (q+bump j) p + bump l) := by
  have src : HighCert.Region (if wr then HighCert.Readable else P) m
      (inArg wr (ptr wr k va j) p) (vaOf wr (q+bump j) p) n := by
    cases wr
    · exact HighCopy.slot_region c.bounds.1 c.bounds.2 b.backed
    · exact b.kernel.sub j n c.fit
  rw [c.source b low fr _ (src.window l hl)]
  have h := src.present l hl
  cases e : peek m (vaOf wr (q+bump j) p + bump l) with
  | none => rw [e] at h; contradiction
  | some v => rfl

theorem Piece.preserve (c : Piece m i va len j n p) (b : Buffers P D wr i k q len s m)
    (h : Span r wr i va len) (low : (s-16).toNat + 96 ≤ 2^32) {l : Nat} (lt : l < j)
    (old : userByteAddress m i (va.toNat+l) true a) :
    offCall s (vaOf wr a (q+bump l)) ∧
      ¬ Window (vaOf wr p (q+bump j)).toNat n (vaOf wr a (q+bump l)) := by
  have pos := c.positive
  have fit := c.fit
  cases wr
  · have outside := b.spillOff (b.kernel.window l (by omega))
    have bound := b.kernel.hi
    change offCall s (q+bump l) ∧ ¬ Window (q+bump j).toNat n (q+bump l)
    constructor
    · unfold offCall Window; unfold Window at outside; omega
    · unfold Window bump
      rw [addr_sum q j (by omega),addr_sum q l (by omega)]
      omega
  · have prior := h.ordered b.tree old c.access lt (by omega)
    have := slot_high (userByteAddress_in_slot old)
    change offCall s a ∧ ¬ Window p.toNat n a
    unfold offCall Window
    omega

theorem Piece.extend (c : Piece m i va len j n p) (b : Buffers P D wr i k q len s m)
    {ref : Ram} (h : Span ref wr i va len) (low : (s-16).toNat + 96 ≤ 2^32)
    (fr : Frame (saved wr i q len s) m r) (bytes : Bytes wr m r i va q j)
    (frame : Frame (fun a => offCall s a ∧ ¬ Window (vaOf wr p (q+bump j)).toNat n a) r t)
    (copy : PrepCopy.Copied r t (vaOf wr p (q+bump j)) (vaOf wr (q+bump j) p) n) :
    Bytes wr m t i va q (j+n) := by
  intro l hl
  by_cases early : l < j
  · obtain ⟨a,access,value⟩ := bytes l early
    exact ⟨a,access,(frame _ (c.preserve b h low early access)).trans value⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
  have hu : u < n := by omega
  have size := c.size
  refine ⟨p+bump u,?_,?_⟩
  · rw [← Nat.add_assoc]
    exact HighCopy.chunk_byte c.access (by omega)
  · have value := (copy u hu).trans (c.sourceByte b low fr hu)
    rw [← bump_add,← BitVec.add_assoc]
    cases wr <;> exact value

end Kernel.Proofs.Direct.UserCopy.Bulk
