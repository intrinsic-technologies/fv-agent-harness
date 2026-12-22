import Kernel.Proofs.ByteFrame
import Kernel.Proofs.DescriptorsTables
import Kernel.Proofs.Initial
import Kernel.Proofs.Tables

namespace Kernel.Proofs.Direct.PrepTables
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Descriptors

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

private theorem below {a : Addr} {n : Nat} (lo : a.toNat + n ≤ 0x1200000) :
    Apart Area a n :=
  ⟨by omega, fun _ hp => .inr (Nat.le_trans lo hp.1)⟩

private theorem above {a : Addr} {n : Nat} (hi : 0x1208000 ≤ a.toNat ∧ a.toNat + n ≤ 2^64) :
    Apart Area a n :=
  ⟨hi.2, fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 hi.1)⟩

private theorem modules (hw : valid w) (k : Nat) (m : Ram) :
    Frame Area m (installBootModules w 0x802000 k m).1 := by
  have hc : Apart Area 0xd00000 w.elfController.size := by
    have size := hw.1.controllerElfValid.2.1
    exact below (show 0xd00000 + w.elfController.size ≤ 0x1200000 by omega)
  unfold installBootModules
  dsimp only
  apply Frame.addZeros (below (by decide))
  apply Frame.add32 (below (by decide))
  apply Frame.add32 (below (by decide))
  apply Frame.addBytes hc
  apply Frame.add32 (below (by decide))
  exact Frame.zeros _ (below (by decide))

private theorem install_region [NetworkConfig] (hw : valid w) (e : PlatformEnv) (k : Nat) (m : Ram) :
    Frame Area (tables m) (installBootTablesAndModules pin w e k m).1 := by
  have hs := hw.1.serviceElfValid.2.1
  have ht := hw.1.toolsElfValid.2.1
  have service : Apart Area 0x900000 w.elfService.size :=
    below (show 0x900000 + w.elfService.size ≤ 0x1200000 by omega)
  have tools : Apart Area 0xb00000 w.elfTools.size :=
    below (show 0xb00000 + w.elfTools.size ≤ 0x1200000 by omega)
  change Frame Area (tables m) (installBootTablesAndModules Kernel.Spec.PinnedKernel.pinnedKernel w e k m).1
  unfold installBootTablesAndModules
  rw [hw.1.layoutIsC6iMetal]
  dsimp only
  iterate 6 apply Frame.add32 (below (by decide))
  refine Frame.trans ?_ (modules hw k _)
  iterate 4 apply Frame.add32 (below (by decide))
  apply Frame.addBytes tools
  apply Frame.addBytes service
  apply Frame.add64 (below (by decide))
  apply Frame.addFold
  · intro i hi r
    have params : Apart Area 0x801000 32 := below (by decide)
    exact Frame.write _ _ _ ((params.sub i 1 (by decide) hi).not_mem (by decide))
  apply Frame.addRange (below (by decide))
  apply Frame.add64 (above (by decide))
  exact Frame.zeros _ (above (by decide))

theorem model_region [NetworkConfig] (hw : valid w) (e : PlatformEnv) (r : Ram) :
    Frame Area (tables (loaded r)) (installed w e r) := by
  unfold installed
  rw [hw.1.layoutIsC6iMetal]
  apply Frame.trans (install_region hw e _ _)
  apply Frame.trans ((paging_frame _).mono ?_)
  · exact (payload_frame hw _).mono (fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide)))
  · exact fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide))

theorem model_tables [NetworkConfig] (hb : Booted pin w e b) :
    ∃ m, Frame Area (tables m) b.cpu.external := by
  obtain ⟨d,_,_,hr⟩ := (entry hb).memory
  rw [hr]
  exact ⟨loaded d.ram,model_region hb.1 e d.ram⟩

def gdtTable : Table := ⟨0x1200000,8,fun i =>
  [0x0000010000000000#64, 0x00af9b000000ffff, 0x00cf93000000ffff, 0x00cf13000000ffff,
   0x00cff3000000ffff, 0x00affb000000ffff, encodeBusyTssDescLo 0x1202000, 0].getD i 0⟩

private theorem past {a : Addr} {n : Nat} (h : 0x1201000 ≤ a.toNat ∧ a.toNat+n ≤ 2^64) :
    Apart (Window 0x1200000 4096) a n :=
  ⟨h.2,fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 h.1)⟩

theorem model_gdt_frame (m : Ram) :
    Frame (Window 0x1200000 4096) (Table.install m gdtTable) (tables m) := by
  unfold tables
  apply Frame.addFold
  · intro i hi r
    have a : Apart (Window 0x1200000 4096) 0x1202068 8193 := past (by decide)
    exact Frame.write _ _ _ ((a.sub i 1 (by decide) hi).not_mem (by decide))
  apply Frame.add16 (past (by decide))
  iterate 3 apply Frame.add64 (past (by decide))
  apply Frame.addZeros (past (by decide))
  apply Frame.addList
  · intro v _ r
    have a : Apart (Window 0x1200000 4096) 0x1201000 4096 := past (by decide)
    have sub := a.sub (16*v.val) 16 (by decide) (by omega)
    apply Frame.add64 (sub.sub 8 8 (by decide) (by decide))
    exact Frame.u64 _ _ (sub.first 8 (by decide))
  exact Frame.zeros _ (past (by decide))

theorem model_gdt [NetworkConfig] (hw : valid w) (e : PlatformEnv) (r : Ram) :
    Frame (Window 0x1200000 4096) (Table.install (loaded r) gdtTable) (installed w e r) :=
  (model_gdt_frame _).trans ((model_region hw e r).mono fun _ hp =>
    ⟨hp.1,Nat.lt_of_lt_of_le hp.2 (by decide)⟩)

theorem model_padding (m : Ram) :
    Frame (Window 0x1200040 4032) m (Table.install m gdtTable) := by
  change Frame _ m ((List.range 8).foldl
    (fun r i => ramWriteU64 r (0x1200000#64 + BitVec.ofNat 64 (8*i)) (gdtTable.word i)) m)
  apply Frame.list
  intro i hi r
  have bound : i < 8 := List.mem_range.mp hi
  have a : Apart (Window 0x1200040 4032) 0x1200000 64 :=
    ⟨by decide,fun _ hp => .inr hp.1⟩
  exact Frame.u64 _ _ (a.sub (8*i) 8 (by decide) (by omega))

end Kernel.Proofs.Direct.PrepTables
