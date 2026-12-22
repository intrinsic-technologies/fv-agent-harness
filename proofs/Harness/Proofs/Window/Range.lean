import Kernel.Spec.Machine.Virtual
import Harness.Proofs.Window.Access

set_option autoImplicit false
set_option maxRecDepth 4096
namespace JobChannel.Startup.Window
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree

variable {pos len : Nat} {live : Present}

theorem subspan (s : Span live pos len) {k n : Nat} (h : k+n ≤ len) :
    Span live (pos+k) n := by
  intro i hi
  rw [Nat.add_assoc]
  exact s (k+i) (by omega)

theorem no_wrap (s : Span live pos len) (nonempty : 0 < len) :
    pos + len < 2^64 := by
  have := limits
  have := (s (len-1) (by omega)).2.1
  omega

theorem address (a : Home) (m : IsMapped live pos) :
    (view a live).vaToPa (BitVec.ofNat 64 pos) = some (word a.data (pos-startVA)) := by
  have := limits
  have hi := m.2.1
  exact translates.mpr (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; exact ⟨m,rfl⟩)

end JobChannel.Startup.Window
