import Kernel.Proofs.ProcessFilesReadRow
import Kernel.Proofs.ProcessFilesReadValue
import Kernel.Proofs.RegistryFileTables

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open SlotModel.SysRead (Stack Post Advanced actual offset inode request)
open SlotModel.DwordCompare.Write (position)
open PrepCopy.Pipe (FixedRows fixedByte tableByte head_nat)
open ProcessView.Files (Description Inode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {i p : Fin 16} {k o : Description} {x z : View} {s ret len : Addr}
  {m n : Ram}

structure ReadMotion (m n : Ram) : Prop where
  keep : Frame FsRun.Metadata m n
  headers : ∀ k : Description, openFile n k = openFile m k
  positions : ∀ (k : Description) (u : Inode), (ofObj m k.val).toNat = u.val →
    position n k = position m k ∨ (position n k).toNat ≤ (inoSize m u.val).toNat

private theorem posAddr (k : Description) :
    (Transport.openFileAddr KernelLinkMap.pinned k.val + 16).toNat = 0x211d60 + 24*k.val + 16 := by
  have a := FsRecovery.reference_nat k.isLt
  exact (addr_sum _ 16 (by omega)).trans (congrArg (· + 16) a)

private theorem pipePosition (f : FixedRows p m n) (k : Description) :
    position n k = position m k := by
  change offset n k = offset m k
  unfold offset
  apply Frame.load f
  have addr := posAddr k
  refine ⟨by omega,by omega,?_⟩
  intro a lo hi
  unfold fixedByte tableByte Window
  rw [head_nat]
  omega

private theorem otherPosition (st : Stack s) (a : Advanced i o s ret len x z)
    (ne : k ≠ o) : position z.ram k = position x.ram k := by
  change offset z.ram k = offset x.ram k
  unfold offset
  apply a.frame.load
  have addr := posAddr k
  have distinct : k.val ≠ o.val := fun eq => ne (Fin.ext eq)
  refine ⟨by omega,by omega,?_⟩
  intro q lo hi
  refine ⟨st.low i (by omega),?_⟩
  unfold Window
  rw [posAddr o]
  omega

private theorem advancedPosition (a : Advanced i o s ret (bump (actual x o)) x z)
    (u : Inode) (index : (ofObj x.ram o.val).toNat = u.val) :
    position z.ram o = position x.ram o ∨
      (position z.ram o).toNat ≤ (inoSize x.ram u.val).toNat := by
  change offset z.ram o = offset x.ram o ∨ (offset z.ram o).toNat ≤ _
  rw [a.off]
  by_cases zero : actual x o = 0
  · left
    rw [zero]
    exact BitVec.add_zero (offset x.ram o)
  right
  have obj : inode x.ram o = u.val := index
  have pos : (request x o).regs[6] = offset x.ram o := by simp [request]
  have limit : actual x o ≤ (inoSize x.ram u.val).toNat - (offset x.ram o).toNat := by
    unfold actual SlotModel.FsRun.Read.length
    rw [obj,pos]
    exact Nat.min_le_left _ _
  have cap := (inoSize x.ram u.val).isLt
  rw [bump,addr_sum _ _ (by omega)]
  omega

theorem readMotion (st : Stack s) (post : Post i s ret x z) : ReadMotion x.ram z.ram := by
  cases post.effect with
  | stopped done =>
    have all := done.records st
    have low : Frame FsRun.TableBytes x.ram z.ram := all.mono fun _ hp => hp.records
    refine ⟨low.mono fun _ hp => .inl hp,FsRun.TableBytes.ofile low,?_⟩
    intro k _ _
    left
    change offset z.ram k = offset x.ram k
    unfold offset
    apply all.load
    have addr := posAddr k
    refine ⟨by omega,by omega,?_⟩
    intro q lo hi
    unfold FsRun.Records
    omega
  | @regular o _ _ _ adv =>
    have low := adv.fields st
    refine ⟨low.mono fun _ hp => .inl hp,FsRun.TableBytes.ofile low,?_⟩
    intro k u obj
    by_cases eq : k = o
    · subst k
      exact advancedPosition adv u obj
    exact .inl (otherPosition st adv eq)
  | @pipe _ p _ _ _ _ pipe =>
    have fr := pipe.rows st
    exact ⟨pipe.metadata st,fr.file,fun k _ _ => .inl (pipePosition fr k)⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular
