import Kernel.Proofs.SysCallDup2ReleasePath
import Kernel.Proofs.FsRecoveryFlags

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport (fdAddr)
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid refAddr ref_nat counted file slot_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m : Ram} {p : Fin 16} {n : BitVec 16} {s : Addr} {x : View}

theorem slot_addr' (p : Fin 16) {d : Addr} (small : d.toNat < 32) :
    slotAddr (procAddr p) d = fdAddr KernelLinkMap.pinned p ⟨d.toNat,small⟩ :=
  BitVec.eq_of_toNat_eq (by rw [slot_nat p small,FsRecovery.Close.fd_nat])

theorem slot_u16 (m : Ram) (p : Fin 16) {d : Addr} (small : d.toNat < 32) :
    (ramReadU16 m (fdAddr KernelLinkMap.pinned p ⟨d.toNat,small⟩)).toNat = (file m p d).toNat := by
  have r := (FsRecovery.descriptor_reads m p ⟨d.toNat,small⟩).1
  unfold file
  rw [slot_addr' p small,r]
  rfl

theorem file_bound (tables : FdTables m) (p : Fin 16) {d : Addr} (small : d.toNat < 32) :
    (file m p d).toNat ≤ 128 := by
  rw [← slot_u16 m p small,← FsRecovery.entry_number,← FsRecovery.slot_number]
  exact tables.slots p ⟨d.toNat,small⟩

theorem refs_counted' (ok : Valid n) (j : Fin 128) (b : (openFile m j).refs ≤ 512)
    (live : (openFile m j).refs ≠ 0) : (openFile (counted m n) j).refs ≠ 0 := by
  have hj := j.isLt
  have hn := ok.2
  have a := fileField_toNat (i := j.val) (off := 0) (by omega)
  have rn := ref_nat ok
  rw [refs_load] at live b ⊢
  unfold counted
  by_cases e : j.val = n.toNat - 1
  · have same : refAddr n = fileField j.val 0 := BitVec.eq_of_toNat_eq (by rw [rn,a]; omega)
    rw [same,Kernel.Proofs.KernelObjects.Ramfs.memLoad_memStore_same32]
    bv_omega
  · rw [read_past]
    · exact live
    · unfold Separate
      rw [rn,a]
      omega

structure PushedWithFramePointer (s : Addr) (x y : View) : Prop extends Pushed s x y where
  bp : y.regs[5] = s+32

theorem pushesWithFramePointer (pc : x.pc = 0x202e36) (sp : x.regs[4] = s+40)
    (area : Inside Workspace s 40) (low : 0x1220000 ≤ s.toNat) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 6 x (PushedWithFramePointer s x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202e36 rfl unchanged) with [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 32 8 (by decide)
  · exact avoidStackAt area low 32 (by decide) _
  slot_avoid_step (mark _ _ ip202e37 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202e3a rfl unchanged) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 24 8 (by decide)
  · exact avoidStackAt area low 24 (by decide) _
  slot_avoid_step (mark _ _ ip202e3c rfl unchanged) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 16 8 (by decide)
  · exact avoidStackAt area low 16 (by decide) _
  slot_avoid_step (mark _ _ ip202e3e rfl unchanged) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 8 8 (by decide)
  · exact avoidStackAt area low 8 (by decide) _
  slot_avoid_step (mark _ _ ip202e40 rfl unchanged) with [BitVec.add_sub_cancel]
  · simpa using area.sub 0 8 (by decide)
  · exact avoidStack area low s ⟨Nat.le_refl _,by omega⟩ _
  apply AvoidCert.done
  refine ⟨⟨rfl,by simp,?_,rfl⟩,?_⟩
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]
  · first | rfl | simp

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
