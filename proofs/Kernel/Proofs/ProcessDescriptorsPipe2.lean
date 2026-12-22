import Kernel.Proofs.ServiceNoFilePipe
import Kernel.Proofs.BlockFrameInstall
import Kernel.Proofs.ProcessChildrenPipe
import Kernel.Proofs.ProcessDescriptorsFrame
import Kernel.Proofs.FsSyscallPipe2Chan
import Kernel.Proofs.FsRecoverySysCloseChannels
import Kernel.Proofs.FsRecoverySysCloseRetains

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Checked.Execution Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.KernelObjects.FdPipe (openFile slotNumber)
open Kernel.Proofs.Direct.FsRun (RuntimeTables KeepsPipe slot_read active_refs fileKind object)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (file_fields)

variable {a : KernelArtifact} {w : InitialWorld} {t : TraceStates} {k l : Nat} {i : Fin 16}

theorem Fixed.pipe2Made (h : Fixed a t k) (seen : ∃ u ≤ k, (t u).cpu.CPL = 3) (le : k ≤ l)
    (inside : BlockFrame.Interior t k l) (caller : BlockFrame.Mutator t i l)
    (m : SlotModel.FsRun.Pipe2.Made i (t k).cpu.external (t l).cpu.external)
    (rtk : RuntimeTables w (t k).cpu.external) (rt : RuntimeTables w (t l).cpu.external)
    (keep : ∀ r, Transport.bootPipe link t k r → KeepsPipe t k l r) : Fixed a t l := by
  refine ⟨?_,h.history.pipe2Made le inside caller m rtk keep,h.copy.pipe2 m,
    h.service.pipe2 m⟩
  obtain ⟨_,f0,f1,j1,j2,_,ends,word,_,_,_,z1,z2,c0,c1⟩ := m.out
  intro q f orig nz hist
  obtain ⟨pp,write,idx,boot,o,oi,⟨num,_⟩,kind,obj⟩ :=
    h.bound q f (original_prior orig seen le) nz (fun u lt c => hist u (by omega) c)
  have out : ¬ (q = i ∧ (f = f0 ∨ f = f1)) := by
    rintro ⟨rfl,e|e⟩ <;> subst e
    · have z := SlotModel.FsRun.Pipe2.cell_val (t k).cpu.external q f
      rw [c0,num] at z
      simp at z
    · have z := SlotModel.FsRun.Pipe2.cell_val (t k).cpu.external q f
      rw [c1,num] at z
      simp at z
  have bnd : (Transport.fdAddr link q f).toNat + 4 ≤ 2^30 := by
    have : (Transport.fdAddr link q f).toNat = 0x20d210 + 912*q.val + 776 + 4*f.val :=
      FsRecovery.descriptor_nat q f
    have := q.isLt
    have := f.isLt
    omega
  have w32 := SlotModel.FsRun.Pipe2.word_read bnd (word q f out)
  have numEq : ramReadU16 (t l).cpu.external (Transport.fdAddr link q f) =
      ramReadU16 (t k).cpu.external (Transport.fdAddr link q f) := by
    rw [FsRun.fd_low,FsRun.fd_low,w32]
  have numL : (ramReadU16 (t l).cpu.external (Transport.fdAddr link q f)).toNat = o.val + 1 := by
    rw [numEq]; exact num
  have slotK : slotNumber (t k).cpu.external q f = o.val + 1 := by
    rw [slot_read]; exact num
  have used := active_refs rtk.balanced slotK
  have n1 : o ≠ j1 := by rintro rfl; exact used z1
  have n2 : o ≠ j2 := by rintro rfl; exact used z2
  have row := ends.rows o n1 n2
  obtain ⟨kk,ok⟩ := file_fields (t k).cpu.external o (idx := o.val+1) rfl
  obtain ⟨kl,ol⟩ := file_fields (t l).cpu.external o (idx := o.val+1) rfl
  have kindNat : fileKind (t l).cpu.external (o.val+1) = fileKind (t k).cpu.external (o.val+1) := by
    rw [← kl,← kk,row]
  have objNat : object (t l).cpu.external (o.val+1) = object (t k).cpu.external (o.val+1) := by
    rw [← ol,← ok,row]
  unfold fileKind at kindNat
  unfold object at objNat
  rw [Nat.add_sub_cancel] at kindNat objNat
  have kindL : ramReadU32 (t l).cpu.external (Transport.openFileAddr link o.val + 4) =
      (if write then 4 else 3) :=
    (UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq kindNat)).trans kind
  have objL : (ramReadU32 (t l).cpu.external (Transport.openFileAddr link o.val + 8)).toNat = pp.val :=
    objNat.trans obj
  exact ⟨pp,write,idx,FsRun.boot_after boot le (keep _ boot),o,oi,
    ⟨numL,rt.balanced.holds q f o numL⟩,kindL,objL⟩

end Kernel.Proofs.Direct.ProcessDescriptors
