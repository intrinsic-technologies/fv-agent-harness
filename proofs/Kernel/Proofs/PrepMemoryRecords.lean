import Kernel.Proofs.PrepMemoryPool
import Kernel.Proofs.BusMemoryWords
import Kernel.Proofs.PrepMemoryCanonical

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Elf
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {m r : Ram}
variable {a b : Nat} {p : Addr}

theorem store32_eq (m : Ram) (a : Addr) (u : UInt32) :
    memStore m a u.toBitVec = ramWriteU32 m a u := by
  have h := BusMemory.write_dword ⟨m,0,[],[]⟩ a u.toBitVec
  rw [bus_store_ram] at h
  exact h

def tailZero (m : Ram) (a : Nat) : Prop :=
  ∀ p : Addr, a ≤ p.toNat → p.toNat < 0x802040 → peek m p = some 0

theorem tailZero.store (h : tailZero m a) (v : UInt32) (fit : a+4 ≤ 0x802040) :
    tailZero (ramWriteU32 m (BitVec.ofNat 64 a) v) (a+4) := by
  intro p lo hi
  have keep : Frame (fun p => a+4 ≤ p.toNat) m (ramWriteU32 m (BitVec.ofNat 64 a) v) := by
    apply Frame.u32
    unfold Apart
    rw [addr_nat (by omega)]
    exact ⟨by omega,fun _ hp => .inr hp⟩
  exact (keep _ lo).trans (h _ (by omega) hi)

theorem tailZero.reset (h : tailZero m a) (fit : a+4 ≤ 0x802040) :
    ramWriteU32 m (BitVec.ofNat 64 a) 0 = m := by
  apply Std.ExtHashMap.ext_getElem?
  intro p
  change peek _ p = peek _ p
  rw [← store32_eq]
  change peek (memStore m (BitVec.ofNat 64 a) (0 : BitVec (8*4))) p = peek m p
  have loc := addr_nat (n := a) (by omega)
  by_cases inside : a ≤ p.toNat ∧ p.toNat < a+4
  · rw [h p inside.1 (by omega)]
    exact zeroed_store _ _ 4 (by omega) p (by
      change (BitVec.ofNat 64 a).toNat ≤ p.toNat ∧ p.toNat < (BitVec.ofNat 64 a).toNat+4
      omega)
  · apply memStore_getElem?_of_ne
    intro i hi eq
    have hi' : i < 4 := hi
    have bound := congrArg BitVec.toNat eq
    rw [addr_sum _ _ (by omega)] at bound
    omega

theorem tailZero.clear (h : tailZero m a) (n : Nat) (fit : a+n ≤ 0x802040) :
    ramWriteZeros m (BitVec.ofNat 64 a) n = m := by
  apply Std.ExtHashMap.ext_getElem?
  intro p
  change peek _ p = peek _ p
  rw [writeZeros_eq,addr_nat (by omega),peek_put _ _ _ _ _ (by omega)]
  split
  · exact (h p (by omega) (by omega)).symm
  · rfl

def pair (m : Ram) (a : Nat) (u v : UInt32) : Ram :=
  ramWriteU32 (ramWriteU32 m (BitVec.ofNat 64 a) u) (BitVec.ofNat 64 (a+4)) v

def descriptorWrites (m : Ram) (a : Nat) (u v : UInt32) : Ram :=
  let r := pair m a u v
  let r := ramWriteU32 r (BitVec.ofNat 64 (a+8)) 0
  ramWriteU32 r (BitVec.ofNat 64 (a+12)) 0

theorem descriptor_eq (h : tailZero m a) (u v : UInt32) (fit : a+16 ≤ 0x802040) :
    descriptorWrites m a u v = pair m a u v ∧ tailZero (pair m a u v) (a+16) := by
  have keep : tailZero (pair m a u v) (a+8) := (h.store u (by omega)).store v (by omega)
  have more : tailZero (pair m a u v) (a+12) := fun p lo hi => keep p (by omega) hi
  refine ⟨?_,fun p lo hi => keep p (by omega) hi⟩
  unfold descriptorWrites
  dsimp only
  rw [keep.reset (by omega),more.reset (by omega)]

def wireRecords (w : InitialWorld) (r : Ram) : Ram :=
  let r := descriptorWrites r 0x802000 0x900000 (0x900000+w.elfService.size).toUInt32
  let r := descriptorWrites r 0x802010 0xb00000 (0xb00000+w.elfTools.size).toUInt32
  let r := descriptorWrites r 0x802020 0 (w.payload 3).size.toUInt32
  descriptorWrites r 0x802030 0xd00000 (0xd00000+w.elfController.size).toUInt32

theorem wireRecords_eq (hw : valid w) (h : tailZero m 0x802000) :
    wireRecords w m = coreRecord w (keyRecord w (firstRecords w m)) := by
  obtain ⟨s,zs⟩ := descriptor_eq h 0x900000 (0x900000+w.elfService.size).toUInt32 (by decide)
  obtain ⟨t,zt⟩ := descriptor_eq zs 0xb00000 (0xb00000+w.elfTools.size).toUInt32 (by decide)
  change tailZero (firstRecords w m) 0x802020 at zt
  obtain ⟨k,zk⟩ := descriptor_eq zt 0 (w.payload 3).size.toUInt32 (by decide)
  have key : pair (firstRecords w m) 0x802020 0 (w.payload 3).size.toUInt32 =
      keyRecord w (firstRecords w m) := by
    unfold pair keyRecord
    rw [zt.reset (by decide),(key_length hw).1]
    exact congrArg (fun r => ramWriteU32 r 0x802024 (w.payload 3).size.toUInt32)
      (zt.clear 32 (by decide)).symm
  rw [key] at k zk
  obtain ⟨c,_⟩ := descriptor_eq zk 0xd00000 (0xd00000+w.elfController.size).toUInt32 (by decide)
  unfold wireRecords
  dsimp only
  rw [s,t]
  change descriptorWrites (descriptorWrites (firstRecords w m) 0x802020 0 (w.payload 3).size.toUInt32)
    0x802030 0xd00000 (0xd00000+w.elfController.size).toUInt32 = _
  rw [k,c] <;> rfl

theorem record_area_zero (hw : valid w) (h : l.Valid w e m) :
    tailZero (params e (relocateAll l w m)) 0x802000 := by
  intro p lo hi
  have lowp : low p := by unfold low; omega
  have out : ¬ bootScratch.contains p := fun hit => by
    have : 0x803000 ≤ p.toNat := hit.1
    omega
  have before : peek (relocateAll l w m) p = some 0 := by
    rw [(relocateAll_post hw h).2 m p lowp,clearWorkspace_frame _ p out,
      roleBlock_frame hw _ p (.inl (by omega)),blank_zero _ lowp]
  have keep : Frame (fun p => 0x802000 ≤ p.toNat) (relocateAll l w m)
      (params e (relocateAll l w m)) := by
    unfold params
    apply Frame.add64
    · refine ⟨by decide,fun _ hp => .inr (Nat.le_trans (by decide) hp)⟩
    exact Frame.block _ _ _ _ (by decide) fun _ hp => .inr (by omega)
  exact (keep p lo).trans before

theorem wire_eq (hw : valid w) (h : l.Valid w e m) :
    header (wireRecords w (params e (relocateAll l w m))) = prepared l w e m := by
  rw [wireRecords_eq hw (record_area_zero hw h)]
  rfl

end Kernel.Proofs.Direct.PrepMemory
