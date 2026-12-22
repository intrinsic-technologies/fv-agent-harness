import Kernel.Proofs.HighCertPublicCopy
import Kernel.Proofs.HighCertCopies
import Kernel.Proofs.HighCopyChunks
import Kernel.Proofs.UserRunFrame

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {a d dst src va s ret : Addr} {u : Fin 16} {m : Ram} {n : Nat}
variable {v : UInt8} {x : View} {D : Addr → Prop}

def SafeRange (w : InitialWorld) (d : Addr) (n : Nat) :=
  ∀ i, i < n → ¬ Fixed w (d + bump i)

theorem SafeRange.offKey (h : SafeRange w d n) : OffKey w d n :=
  fun i hi secret => h i hi (.inr (.inl secret))

theorem safeSlot (hw : valid w) (lo : (c6iMetalLayout.slotBase u).toNat ≤ d.toNat)
    (hi : d.toNat+n ≤ (c6iMetalLayout.slotBase u).toNat + c6iMetalLayout.slotSize u) :
    SafeRange w d n := by
  intro i hit fixed
  apply (UserRun.fixed_away (i := u) hw fixed).1
  change (c6iMetalLayout.slotBase u).toNat ≤ (d+bump i).toNat ∧
    (d+bump i).toNat < (c6iMetalLayout.slotBase u).toNat + c6iMetalLayout.slotSize u
  have := (HighCopy.slot u lo hi).hi
  unfold bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem safeSmall (hw : valid w) (u : Fin 16) {j : Nat} (hj : j < 32) (k : Fin 512) :
    SafeRange w (SlotMap.base4K u j k) 4096 := by
  obtain ⟨_,⟨_,lo,hi⟩,_⟩ := SlotMap.base4K_geometry u hj k
  exact safeSlot hw lo hi

theorem safeMapped (hw : valid w) {addr : Nat} {wr : Bool}
    (access : userByteAddress m u addr wr d) (fit : n ≤ 4096 - addr%4096) :
    SafeRange w d n := by
  intro i hit fixed
  exact (UserRun.fixed_away (i := u) hw fixed).1
    (userByteAddress_in_slot (HighCopy.chunk_byte (i := i) access (by omega)))

theorem safePool (hw : valid w) (pool : FsRun.PoolSpan w dst d n) : SafeRange w d n :=
  fun i hi => ((pool.fixed hw).sub i 1 (by decide) hi).not_mem (by decide)

theorem safeDma (hw : valid w) (lo : 0x1600000 ≤ d.toNat) (hi : d.toNat+n ≤ 0x1a00000) :
    SafeRange w d n := by
  intro i hit fixed
  apply fixed_disjoint hw _ fixed
  left
  change 0x1600000 ≤ (d + bump i).toNat ∧ (d + bump i).toNat < 0x1a00000
  unfold bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem Protects.copy (h : SafeRange w d n) : Protects w (HighCopy.Journal m d a n) := by
  rintro _ _ ⟨i,hi,rfl,_⟩
  exact h i hi

theorem Protects.fill (h : SafeRange w d n) : Protects w (FillJournal d n v) := by
  rintro _ _ ⟨i,hi,rfl,_⟩
  exact h i hi

theorem Protects.rx (hw : valid w) : Protects w (HighCopy.RxLog m u va a n) := by
  rintro _ _ ⟨_,_,access,_⟩ fixed
  exact (UserRun.fixed_away (i := u) hw fixed).1 (userByteAddress_in_slot access)

theorem Protects.tx (hw : valid w) (lo : enaTxBufBase ≤ d.toNat)
    (hi : d.toNat+n ≤ enaTxBufBase + enaTxBufPoolSize) :
    Protects w (HighCopy.TxLog m u va d n) := by
  rintro _ _ ⟨i,hit,rfl,_⟩
  exact safeDma hw (Nat.le_trans (by decide) lo) (Nat.le_trans hi (by decide)) i hit

namespace PublicTrack
open HighCopy

theorem zero_called (call : Direct.Cert 1 x (ZeroCalled s ret dst d x))
    (sp : x.regs[4] = s+16) (safe : SafeRange w d 4096) :
    PublicTrack w D (FillJournal d 4096 0) 2061 x (Zeroed s ret dst d x) :=
  (PublicTrack.ofDirect call).bind (k := 2060) fun _ c =>
    (PublicTrack.kzero_page c.entry safe.offKey
      (fun k hk => ⟨k,hk,rfl,rfl⟩)).weaken fun _ post => c.finish sp post

end PublicTrack

end Kernel.Proofs.Direct.HighCert

namespace Kernel.Proofs.Direct.SlotModel.HighCert
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
slot_rule HighCert.PublicTrack.zero_called
end Kernel.Proofs.Direct.SlotModel.HighCert
