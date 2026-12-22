import Kernel.Proofs.LoaderSpanModule
import Kernel.Proofs.LoaderSpanPrefix

namespace Kernel.Proofs.Direct.LoaderSpan

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {m r orig : Ram} {l : Loader} {w : InitialWorld} {env : PlatformEnv}
variable {a p : Addr} {s t : GrubBoot.State} {bytes : ByteArray} {n : Nat}

def Zeroed (m : Ram) (region : PhysRange) : Prop :=
  ∀ p, region.contains p → peek m p = some 0

theorem zeroed_write (m : Ram) (a : Addr) (n : Nat) (fits : a.toNat + n ≤ 2^64) :
    Zeroed (ramWriteZeros m a n) ⟨a,n⟩ := by
  intro p hp
  change a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n at hp
  rw [writeZeros_eq, peek_put _ _ _ _ _ fits, ite_eq_left hp]

theorem zeroed_store (m : Ram) (a : Addr) (n : Nat) (fits : a.toNat + n ≤ 2^64) :
    Zeroed (memStore m a (0 : BitVec (8*n))) ⟨a,n⟩ := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := offset hp
  have e := memStore_getElem?_self_of_le m a (0 : BitVec (8*n)) (by omega) i (by omega)
  exact e.trans (by simp [storedByte])

theorem host_byte (x : Module l w m 2 a (w.payload 3)) (i : Nat) (hi : i < (w.payload 3).size) :
    ScrubSourceByte w l (a + BitVec.ofNat 64 i) :=
  ⟨a,x.source,member x.fits hi⟩

theorem erase_host (x : Module l w m 2 a (w.payload 3)) (h : PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l orig r) :
    let next := ramWriteZeros r a (w.payload 3).size
    PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l orig next ∧ Zeroed next ⟨a,(w.payload 3).size⟩ :=
  ⟨write_zeros h _ _ (fun i hi => .inr (host_byte x i hi)), zeroed_write _ _ _ x.fits⟩

def required (w : InitialWorld) (l : Loader) (p : Addr) : Prop :=
  ScrubSourceByte w l p ∧ ¬ DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p

theorem scrubbed_at (h : SourceScrubbed Kernel.Spec.PinnedKernel.pinnedKernel w l s) (hp : required w l p) :
    peek s.cpu.external p = some 0 := by
  obtain ⟨⟨a,src,inside⟩,out⟩ := hp
  obtain ⟨i,hi,rfl⟩ := offset inside
  exact h a src i hi out

theorem scrubbed_iff (valid : l.Valid w env orig) :
    SourceScrubbed Kernel.Spec.PinnedKernel.pinnedKernel w l s ↔ ∀ p, required w l p → peek s.cpu.external p = some 0 := by
  refine ⟨fun h _ hp => scrubbed_at h hp, ?_⟩
  intro erased a src i hi _ out
  obtain ⟨b,x⟩ := host valid
  obtain rfl := Option.some.inj (x.source.symm.trans src)
  exact erased _ ⟨⟨_,src,member x.fits hi⟩,out⟩

end Kernel.Proofs.Direct.LoaderSpan
