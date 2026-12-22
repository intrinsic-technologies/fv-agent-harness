import Kernel.Proofs.SysCallDup2Put
import Kernel.Proofs.FsRecoveryPutPrepare
import Kernel.Proofs.FsRecoveryPutFrame
import Kernel.Proofs.FsRecoveryClear
import Kernel.Proofs.FsRecoveryForkTables

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport (fdAddr)
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid refAddr ref_nat counted slot_nat flag_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m : Ram} {n : BitVec 16} {s : Addr} {x : View} {words : Nat}

theorem counted_wf (m : Ram) (ok : Valid n) :
    RamWriteFrame m (counted m n) [⟨(refAddr n).toNat,4⟩] := by
  have addr := ref_nat ok
  have hi := ok.2
  exact Linked.store_frame _ _ _ (by omega)

theorem counted_inv (inv : RamfsInv words m) (ok : Valid n) : RamfsInv words (counted m n) := by
  have addr := ref_nat ok
  have hi := ok.2
  exact inv.frame_off (counted_wf m ok) (by simp; omega)

theorem ref_field (ok : Valid n) :
    refAddr n = fileField (⟨n.toNat-1,by have := ok.2; omega⟩ : Fin 128).val 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [ref_nat ok,fileField_toNat (by have := ok.2; omega)]
  simp

theorem counted_tables (ok : Valid n)
    (live : (openFile m ⟨n.toNat-1,by have := ok.2; omega⟩).refs ≠ 0) :
    PreservesTables m (counted m n) := by
  unfold counted
  rw [ref_field ok]
  exact refs_store m _ _ (fun _ => live)

theorem frame_wf (area : Inside Workspace s 40) (low : 0x1220000 ≤ s.toNat) (x : View) :
    RamWriteFrame x.ram (frame s x) [⟨s.toNat,40⟩] := by
  have bound := area.1
  have a8 : (s+8).toNat = s.toNat+8 := addr_sum s 8 (by omega)
  have a16 : (s+16).toNat = s.toNat+16 := addr_sum s 16 (by omega)
  have a24 : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  have a32 : (s+32).toNat = s.toNat+32 := addr_sum s 32 (by omega)
  unfold frame
  refine (((((RamWriteFrame.refl _ _).memStore _ ?_).memStore _ ?_).memStore _ ?_).memStore _
    ?_).memStore _ ?_ <;>
    exact KernelObjects.Ramfs.inRegions_head (by dsimp only; omega)

theorem frame_tables (area : Inside Workspace s 40) (low : 0x1220000 ≤ s.toNat) (x : View) :
    PreservesTables x.ram (frame s x) :=
  FsRecovery.Close.tables_high (frame_wf area low x) (by simp; omega)

theorem frame_inv (area : Inside Workspace s 40) (low : 0x1220000 ≤ s.toNat)
    (inv : RamfsInv words x.ram) : RamfsInv words (frame s x) :=
  inv.frame_high (frame_wf area low x) (by simp; omega)

theorem push_wf (low : 0x1220008 ≤ s.toNat) (hi : s.toNat ≤ 0x1240000) (m : Ram) (v : Addr) :
    RamWriteFrame m (memStore m (s-8) v) [⟨(s-8).toNat,8⟩] := by
  have down : (s - 8).toNat = s.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 8 ≤ s.toNat; omega))]
    rfl
  exact Linked.store_frame _ _ _ (by rw [down]; omega)

theorem push_tables (low : 0x1220008 ≤ s.toNat) (hi : s.toNat ≤ 0x1240000) (m : Ram) (v : Addr) :
    PreservesTables m (memStore m (s-8) v) := by
  have down : (s - 8).toNat = s.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 8 ≤ s.toNat; omega))]
    rfl
  exact FsRecovery.Close.tables_high (push_wf low hi m v) (by simp; omega)

theorem push_inv (low : 0x1220008 ≤ s.toNat) (hi : s.toNat ≤ 0x1240000) (inv : RamfsInv words m)
    (v : Addr) : RamfsInv words (memStore m (s-8) v) := by
  have down : (s - 8).toNat = s.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 8 ≤ s.toNat; omega))]
    rfl
  exact inv.frame_high (push_wf low hi m v) (by simp; omega)

theorem put_clear (m : Ram) (p : Fin 16) {d : Addr} (small : d.toNat < 32) :
    Fcntl.put m p d 0 0 = FsRecovery.Close.clear m p ⟨d.toNat,small⟩ := by
  have a := slot_nat p small
  have f := flag_nat p small
  have c := FsRecovery.Close.fd_nat p ⟨d.toNat,small⟩
  have c2 := FsRecovery.Close.fd_nat2 p ⟨d.toNat,small⟩
  have e1 : slotAddr (procAddr p) d = fdAddr KernelLinkMap.pinned p ⟨d.toNat,small⟩ :=
    BitVec.eq_of_toNat_eq (by rw [a,c])
  have e2 : Fcntl.flagAddr p d = fdAddr KernelLinkMap.pinned p ⟨d.toNat,small⟩ + 2#64 :=
    BitVec.eq_of_toNat_eq (by rw [f,c2,a])
  unfold Fcntl.put FsRecovery.Close.clear
  rw [e1,e2]
  rfl

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
