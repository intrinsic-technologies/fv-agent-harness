import Kernel.Proofs.FsRecoveryPutEnds
import Kernel.Proofs.FsRecoveryForkTables
import Kernel.Proofs.FsRecoveryPutTables

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv SecretInv)
open Kernel.Proofs.Direct.FsRun (linked_slot slot_read Balanced Ends points)
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat descriptor_reads same_entry file_refs)
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n : Ram} {i q : Fin 16} {d f : Fin 32} {j : Fin 128} {words nk : Nat} {ksz : Addr}

def handle (m : Ram) (i : Fin 16) (d : Fin 32) := memLoad m (fdAddr lm i d) 16
def flags (m : Ram) (i : Fin 16) (d : Fin 32) := memLoad m (fdAddr lm i d + 2) 8

def clear (m : Ram) (i : Fin 16) (d : Fin 32) :=
  let a := fdAddr lm i d
  memStore (memStore m a 0#16) (a+2) 0#8

theorem flags_nat (i : Fin 16) (d : Fin 32) :
    (fdAddr lm i d + 2).toNat = (fdAddr lm i d).toNat + 2 := by
  rw [BitVec.toNat_add,descriptor_nat]
  change (_ + 2) % 2^64 = _
  omega

theorem number_eq (m : Ram) (i : Fin 16) (d : Fin 32) : (handle m i d).toNat = slotNumber m i d := by
  rw [slotNumber_eq,linked_slot]
  rfl

theorem clear_zero (m : Ram) (i : Fin 16) (d : Fin 32) :
    handle (clear m i d) i d = 0 ∧ flags (clear m i d) i d = 0 := by
  have := descriptor_nat i d
  have := flags_nat i d
  unfold handle flags clear
  dsimp only
  rw [load_apart (0#8) (by omega) (by omega) (by omega)]
  exact ⟨memLoad_memStore_same _ _ _ (by decide) (by decide),
    memLoad_memStore_same _ _ _ (by decide) (by decide)⟩

theorem clear_tables (m : Ram) (i : Fin 16) (d : Fin 32) :
    PreservesTables m (clear m i d) := by
  unfold clear
  rw [← linked_slot]
  exact PreservesTables.trans (slot_clear m i d) (flag_store _ i d _)

theorem clear_frame (m : Ram) (i : Fin 16) (d : Fin 32) :
    RamWriteFrame m (clear m i d) [⟨(fdAddr lm i d).toNat,3⟩] := by
  have := descriptor_nat i d
  have := flags_nat i d
  refine ((RamWriteFrame.refl _ _).memStore _ ?_).memStore _ ?_ <;>
    exact KernelObjects.Ramfs.inRegions_head (by dsimp only; omega)

def OffCell (i : Fin 16) (d : Fin 32) (a : Addr) :=
  a.toNat < (fdAddr lm i d).toNat ∨ (fdAddr lm i d).toNat + 3 ≤ a.toNat

theorem clear_fixed (m : Ram) (i : Fin 16) (d : Fin 32) :
    Frame (OffCell i d) m (clear m i d) := by
  intro a h
  apply (clear_frame m i d).outside
  simp only [outside_cons,outside_nil]
  unfold OffCell at h
  omega

theorem entry_other (h : Frame (OffCell i d) m n) (ne : q ≠ i ∨ f ≠ d) :
    Direct.FsRecovery.entry n q f = Direct.FsRecovery.entry m q f := by
  have := descriptor_nat i d
  have := descriptor_nat q f
  apply h.load
  refine ⟨by omega,by omega,fun a lo hi => ?_⟩
  unfold OffCell
  omega

theorem clear_inv (inv : RamfsInv words m) (i : Fin 16) (d : Fin 32) :
    RamfsInv words (clear m i d) := by
  have := descriptor_nat i d
  exact inv.frame_off (clear_frame m i d) (by simp; omega)

theorem clear_secret (sec : SecretInv nk ksz m) (i : Fin 16) (d : Fin 32) :
    SecretInv nk ksz (clear m i d) := by
  have := descriptor_nat i d
  exact secret_off sec (clear_tables m i d) (clear_frame m i d) (by simp; omega)

def ObjectArea (a : Addr) : Prop := 0x211d60 ≤ a.toNat ∧ a.toNat < 0x222ae0

theorem clear_objects (m : Ram) (i : Fin 16) (d : Fin 32) :
    Frame ObjectArea m (clear m i d) := by
  have := descriptor_nat i d
  exact (clear_fixed m i d).mono fun _ h => .inr (by unfold ObjectArea at h; omega)

theorem same_file (h : Frame ObjectArea m n) (j : Fin 128) : openFile n j = openFile m j := by
  have field (off : Nat) (ho : off ≤ 8) :
      memLoad n (fileField j off) 32 = memLoad m (fileField j off) 32 := by
    have := fileField_toNat (i := j.val) (off := off) (by omega)
    apply h.load
    exact ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩
  rw [openFile_eq,openFile_eq,field 0 (by decide),field 4 (by decide),field 8 (by decide)]

theorem same_ends (h : Frame ObjectArea m n) (p : Fin 16) : SameEnds m n p := by
  intro k hk
  have := pipeField_toNat (i := p.val) (off := k) (by omega)
  apply h.load
  exact ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩

theorem keep_ends (h : Frame ObjectArea m n) (ends : Ends m) : Ends n := by
  apply ends.keep _ (fun p => (same_ends h p).fields)
  intro j
  rw [same_file h]
  exact ⟨Iff.rfl,rfl,rfl⟩

theorem balanced_live (bal : Balanced m) (slot : (handle m i d).toNat = j.val+1) :
    (openFile m j).refs ≠ 0 := by
  rw [number_eq,slot_read] at slot
  rw [file_refs]
  exact fun eq => bal.holds i d j slot (UInt32.toNat_inj.mp eq)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
