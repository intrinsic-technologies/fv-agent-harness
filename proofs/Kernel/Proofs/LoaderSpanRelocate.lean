import Kernel.Proofs.LoaderSpanModule

namespace Kernel.Proofs.Direct.LoaderSpan

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {m r orig : Ram} {a b : Addr} {bytes : ByteArray} {P : Addr → Prop} {n i : Nat}
variable {l : Loader} {w : InitialWorld} {env : PlatformEnv}

theorem word32 (hf : Frame P m r) (a : Addr)
    (inside : ∀ i, i < 4 → P (a + BitVec.ofNat 64 i)) :
    ramReadU32 r a = ramReadU32 m a := by
  have same (i : Nat) (hi : i < 4) :
      ramReadByte r (a + BitVec.ofNat 64 i) = ramReadByte m (a + BitVec.ofNat 64 i) :=
    congrArg (fun x : Option UInt8 => x.getD 0) (hf _ (inside i hi))
  have h0 := same 0 (by decide)
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h0
  unfold ramReadU32
  rw [h0, show ramReadByte r (a+1) = ramReadByte m (a+1) from same 1 (by decide),
    show ramReadByte r (a+2) = ramReadByte m (a+2) from same 2 (by decide),
    show ramReadByte r (a+3) = ramReadByte m (a+3) from same 3 (by decide)]

theorem Module.frame (x : Module l w m i a bytes)
    (payload : Frame (PhysRange.mk a bytes.size).contains m r)
    (desc : Frame (PhysRange.mk (descriptor l i) 16).contains m r) :
    Module l w r i a bytes := by
  have fits : (descriptor l i).toNat + 16 ≤ 2^64 := safe_fits x.descriptor_safe
  refine ⟨x.toContents.frame payload,x.source,x.file,x.lo,?_,?_,x.safe,x.descriptor_safe,
    backed_frame x.descriptor_backed desc,x.service,x.tools,x.stage⟩
  · rw [word32 desc _ (fun _ hi => member fits (by omega))]
    exact x.start
  · rw [word32 desc _]
    · exact x.stop
    · intro j hj
      rw [show descriptor l i + 4 = descriptor l i + BitVec.ofNat 64 4 from rfl,
        BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact member fits (by omega)

theorem Contents.after_bytes (x : Contents m a bytes) (dst : Addr) (other : ByteArray)
    (bound : dst.toNat + other.size ≤ 2^64)
    (sep : PhysRange.disjoint ⟨dst,other.size⟩ ⟨a,bytes.size⟩) :
    Contents (ramWriteBytes m dst other) a bytes :=
  x.frame (Frame.bytes m other (separate_apart sep bound))

theorem Contents.after_zeros (x : Contents m a bytes) (dst : Addr) (len : Nat)
    (bound : dst.toNat + len ≤ 2^64)
    (sep : PhysRange.disjoint ⟨dst,len⟩ ⟨a,bytes.size⟩) :
    Contents (ramWriteZeros m dst len) a bytes :=
  x.frame (Frame.zeros m (separate_apart sep bound))

theorem store_frame (m : Ram) (b : Addr) (v : BitVec n) (apart : Apart P b (n / 8)) :
    Frame P m (memStore m b v) := by
  intro p hp
  apply memStore_getElem?_of_ne
  intro j hj eq
  exact (apart.sub j 1 (by decide) hj).not_mem (by decide) (eq.symm ▸ hp)

end Kernel.Proofs.Direct.LoaderSpan
