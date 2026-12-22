import Harness.Proofs.Virtual.Install
import Harness.Proofs.Window.Transfer

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Startup.Virtual
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window
open X86.Machine.Bindings.PhysicalAccess
variable {a : Home} {live : Present}

open JobChannel.CoreTransfer

def place (a : Home) (m : Ram) (v : Address) (b : Bytes) :=
  scatter m (cells (Window.base a v.toNat) b.length) b

variable {m : Ram} {v x : Address} {b data : Bytes}

theorem placed_bytes (s : Span live v.toNat b.length) (a : Home) (m : Ram) :
    Resident (virtual a live (place a m v b)) v b := by
  have short : b.length < 2^64 := by
    by_cases pos : 0 < b.length
    · have := no_wrap s pos
      omega
    · omega
  exact (resident_iff s).mpr (scatter_resident _ _ short)

theorem placement (a : Home) (m : Ram) (v : Address) (b : Bytes) :
    Within a v.toNat b.length m (place a m v b) := by
  intro x miss
  apply scatter_frame
  intro member
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp member
  exact miss i (List.mem_range.mp hi) eq

theorem untouched {m' : Ram} {n : Nat} (s : Span live v.toNat n) (t : Span live x.toNat b.length)
    (h : Within a v.toNat n m m') (dis : v.toNat+n ≤ x.toNat ∨ x.toNat+b.length ≤ v.toNat)
    (r : Resident (virtual a live m) x b) : Resident (virtual a live m') x b := by
  intro i hi
  rw [h.other s (u := bump x i) (fun k hk eq => ?_)]
  · exact r i hi
  · have clash := congrArg BitVec.toNat eq
    rw [advanced s (by omega),advanced t (by omega)] at clash
    omega

theorem place_after (s : Span live v.toNat data.length) (t : Span live x.toNat b.length)
    (dis : v.toNat+data.length ≤ x.toNat ∨ x.toNat+b.length ≤ v.toNat)
    (r : Resident (virtual a live m) x b) :
    Resident (virtual a live (place a m v data)) x b :=
  untouched s t (placement a m v data) dis r

theorem install_read (a : Home) (live : Present) (m : Ram) (x : Address) :
    PhysicalMemory.read (virtual a live (install a live m)) x =
    PhysicalMemory.read (virtual a live m) x := by
  cases eq : (Window.view a live).vaToPa x with
  | none => simp [PhysicalMemory.read,eq]
  | some p =>
    rw [mapped_read _ eq,mapped_read _ eq]
    exact preserves _ _ _ (by rw [(exact_address eq).1]; omega)

theorem install_preserves (pre : Resident (virtual a live m) v b) :
    Resident (virtual a live (install a live m)) v b := by
  intro i hi
  rw [install_read]
  exact pre i hi

end JobChannel.Startup.Virtual
