import Kernel.Proofs.RamfsState
import Kernel.Proofs.RegistryFree

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Ramfs
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution

set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k : Nat}

theorem zero_ofPaging (hb : Booted pin w e b) (q : Paging.Returned e sig b k a)
    (p : Addr) (lo : 0x20d210 ≤ p.toNat) (hi : p.toNat < 0x629940) :
    peek a.cpu.external p = some 0 := by
  have bss : inBSS p := by unfold inBSS; omega
  exact (q.data p ⟨.inr bss,by unfold Window; omega⟩).trans (boot_bss hb p bss)

theorem bytes_ofPaging (hb : Booted pin w e b) (q : Paging.Returned e sig b k a)
    {start size : Nat} (lo : 0x20d210 ≤ start) (hi : start + size ≤ 0x629940) :
    Bytes a.cpu.external start size (fun _ => 0) := by
  intro i lt
  apply zero_ofPaging hb q
  all_goals rw [addr_nat (by omega)]; omega

theorem Caller.ofPaging (hb : Booted pin w e b) (q : Paging.Returned e sig b k a) :
    Caller (bootSecretKeyLen w) (view a) :=
  ⟨q.pc,q.sp,q.bx.trans (Direct.entry hb).rdi,(key_length (w := w) hb.1).2.1,
    bytes_ofPaging hb q (by decide) (by decide),
    bytes_ofPaging hb q (by decide) (by decide)⟩

theorem empty_ofPaging (hb : Booted pin w e b) (q : Paging.Returned e sig b k a) :
    Registry.EmptyFiles a.cpu.external := by
  intro p hp
  have bounds := Registry.file_bounds hp
  exact zero_ofPaging hb q p bounds.1 (by omega)

theorem free_ofPaging (hb : Booted pin w e b) (q : Paging.Returned e sig b k a) :
    Registry.FreeSlots a.cpu.external := by
  intro p hp
  have bounds := Registry.free_bounds hp
  exact zero_ofPaging hb q p (by omega) (by omega)

theorem pool_ofPaging (hb : Booted pin w e b) (q : Paging.Returned e sig b k a) :
    memLoad a.cpu.external 0x20d000 64 = 0x100000000 := by
  have pool : WordAt b.cpu.external 0x20d000 0x100000000 :=
    Paging.layout_word hb (by decide) (by decide) (by decide +kernel)
  rw [q.data.load,pool.read]
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at lo hi
  exact ⟨.inl (by unfold inData; omega),by unfold Window; omega⟩

end Kernel.Proofs.Direct.Ramfs
