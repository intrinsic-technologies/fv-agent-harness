import Kernel.Proofs.HighCopyPool

namespace Kernel.Proofs.Direct.HighCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {s ret dst d src a : Addr} {n : Nat} {x y : View} {m : Ram}
variable {D P : Addr → Prop} {u : Fin 16}

theorem kva_high (h : HighCert.Region P m (kva d) d n) : BusMemory.High (kva d) d n := by
  rcases h.mapping with high | ⟨eq,low⟩
  · exact high
  · have := low.1
    unfold kva at eq
    have bad := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add] at bad
    simp only [BitVec.reduceToNat] at bad
    omega

theorem same_low (h : HighCert.Region P m d d n) : Inside P d n := by
  rcases h.mapping with high | ⟨_,low⟩
  · have := high.offset
    omega
  · exact low

theorem Args.low_high (h : Args s ret (kva d) a n x)
    (out : HighCert.Store x.ram (kva d) d n) (inp : HighCert.Read x.ram a a n)
    (spill : Separate s 8 a n) : Caller s ret (kva d) d a a n x := by
  have := h.stack.1
  have := (kva_high out).lo
  have := out.hi
  have := (same_low inp).1
  exact ⟨h,fun _ => inp,fun _ => out,fun _ => spill,fun _ => by unfold Separate; omega,
    fun _ => by unfold Separate; omega⟩

theorem Args.module_slot {bytes : ByteArray} {off : Nat}
    (h : Args s ret (kva d) (a+bump off) n x)
    (image : LoaderSpan.Contents x.ram a bytes)
    (start : 0x900000 ≤ a.toNat) (stop : a.toNat+bytes.size ≤ 0xe80000)
    (fit : off+n ≤ bytes.size)
    (lo : (c6iMetalLayout.slotBase u).toNat ≤ d.toNat)
    (hi : d.toNat+n ≤ (c6iMetalLayout.slotBase u).toNat + c6iMetalLayout.slotSize u)
    (back : UserRun.SlotBacked x.ram u) :
    Caller s ret (kva d) d (a+bump off) (a+bump off) n x := by
  apply h.low_high (slot_region lo hi back) ((module_read image start stop).sub off n fit)
  have hs := h.stack.2.2 s (by omega) (by omega)
  unfold Workspace at hs
  unfold Separate bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem module_stable (hi : a.toNat+n ≤ 0xe80000) : Stable D a n := by
  intro i bound dma
  unfold HighCert.Dma bump at dma
  rw [addr_sum _ _ (by omega)] at dma
  omega

theorem dma_stable (hi : a.toNat+n ≤ 2^64) : Stable (Window a.toNat n) a n := by
  intro i bound _
  unfold Window bump
  rw [addr_sum _ _ (by omega)]
  omega

def Journal (m : Ram) (d a : Addr) (n : Nat) (p : Addr) (v : UInt8) : Prop :=
  ∃ i < n, p = d+bump i ∧ peek m (a+bump i) = some v

theorem journal (m : Ram) (d a : Addr) (n : Nat) : Log (Journal m d a n) m d a n :=
  fun i hi _ hv => ⟨i,hi,rfl,hv⟩

end Kernel.Proofs.Direct.HighCopy
