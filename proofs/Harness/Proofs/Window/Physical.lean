import Kernel.Spec.Machine.Virtual
import Harness.Proofs.Window.Split

set_option autoImplicit false
set_option maxRecDepth 4096
namespace JobChannel.Startup.Window
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree

open X86.Machine.Bindings.PhysicalAccess

variable {a : Home} {live : Present} {v : Address} {n : Nat} {ram ram' : Ram}

theorem reaches_byte (a : Home) (span : Span live v.toNat n) {k : Nat} (lt : k < n) :
    (view a live).vaToPa (v + BitVec.ofNat 64 k) =
      some (base a v.toNat + BitVec.ofNat 64 k) := by
  simpa only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] using at_byte a span k lt

theorem same_assembly {pick byte : Nat → UInt8} (eq : ∀ i < n/8, pick i = byte i) :
    assembleBytes n (n/8) pick = assembleBytes n (n/8) byte := by
  unfold assembleBytes
  simp only [Int.toNat_natCast]
  have fold (xs : List Nat) (ok : ∀ i ∈ xs, i < n/8) (x : BitVec n) :
      xs.foldl (fun acc i => acc ||| (BitVec.ofNat n (pick i).toNat <<< (8*i))) x =
      xs.foldl (fun acc i => acc ||| (BitVec.ofNat n (byte i).toNat <<< (8*i))) x := by
    induction xs generalizing x with
    | nil => rfl
    | cons i is ih =>
      rw [List.foldl_cons,List.foldl_cons,eq i (ok _ List.mem_cons_self)]
      exact ih (fun j hj => ok j (List.mem_cons_of_mem i hj)) _
  exact fold _ (fun _ => List.mem_range.mp) 0

theorem same_write (a : Home) (m : Ram) (span : Span live v.toNat (n/8)) (value : BitVec n) :
    (memStore (virtual a live m) v value).ram = memStore m (base a v.toNat) value := by
  let byte i := UInt8.ofNat (value.toNat >>> (8*i))
  have fold (l : List Nat) (ok : ∀ i ∈ l, i < n/8) (x : View (view a live)) :
      (l.foldl (fun y i => PhysicalMemory.write y (v + BitVec.ofNat 64 i) (byte i)) x).ram =
        l.foldl (fun r i => r.insert (base a v.toNat + BitVec.ofNat 64 i) (byte i)) x.ram := by
    induction l generalizing x with
    | nil => rfl
    | cons i is ih =>
      simp only [List.foldl_cons]
      rw [← mapped_write x (reaches_byte a span (ok _ List.mem_cons_self)) (byte i)]
      exact ih (fun j hj => ok j (List.mem_cons_of_mem i hj)) _
  exact fold _ (fun _ => List.mem_range.mp) ⟨m⟩

variable [b : Bindings] {s : RamState}

structure Ready (a : Home) (live : Present) (s : RamState) : Prop where
  image : Image a live s.external
  cap : (a.data+pages)*4096 ≤ 2^physicalBits
  ctl : Controls (view a live) s
  wb : WriteBack a live s

structure Buffer (a : Home) (live : Present) (s : RamState) (l : Address_Translation)
    (n : Nat) : Prop where
  num : l.num_bytes = ↑(n/8 : Nat)
  whole : n % 8 = 0
  pos : 0 < n/8
  bound : n/8 ≤ 4096
  shadow : l.is_shadow_stack_access = false
  user : l.translation_cpl = 3
  explicit : l.is_implicit_supervisor_mode_access = false
  span : Span live l.linear_address.toNat (n/8)
  bytes : ∀ k < n/8, (PhysicalMemory.read (virtual a live s.external)
    ((show BitVec 64 from l.linear_address) + BitVec.ofNat 64 k)).isSome

variable {l : Address_Translation}

omit b in
theorem Buffer.present (buf : Buffer a live s l n) :
    ∀ k < n/8, (PhysicalMemory.read s.external (base a l.linear_address.toNat +
      BitVec.ofNat 64 k)).isSome := by
  intro k lt
  have read := buf.bytes k lt
  rw [mapped_read _ (reaches_byte a buf.span lt)] at read
  exact read

end JobChannel.Startup.Window
