import Kernel.Proofs.ProcessFileRegularLive
import Kernel.Proofs.ProcessFileRegularScan
import Kernel.Proofs.ProcessFileRegularRelease
import Kernel.Proofs.ProcessFileRegularPark
import Kernel.Proofs.ProcessFileRegularReadv

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open Kernel.Proofs.SymbolRegions
open SlotModel.SysSeek (ReadByte rowRead onReads)
open SlotModel.FsRecovery.Close (Survivors)
open SlotModel.DwordCompare.Write (position)
open ProcessView.Files (Description Inode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram}

theorem LiveTables.transport (old : LiveTables m) (ino : Survive m n) (desc : Survivors m n)
    (pos : ∀ k : Description, (openFile n k).refs ≠ 0 → ofKind n k.val = 1 →
      ∀ u : Inode, (ofObj m k.val).toNat = u.val →
        position n k = position m k ∨ (position n k).toNat < 2^63) : LiveTables n := by
  constructor
  · intro u live
    have fields := ino _ u.isLt (.inr live)
    have mode : inoMode m u.val = inoMode n u.val := fields 16 32 (by decide)
    have size : inoSize m u.val = inoSize n u.val := fields 8 64 (by decide)
    unfold Node
    rw [← mode,← size]
    exact old.nodes u (fun zero => live (fields.id.symm.trans zero))
  intro k busy u obj live
  have fields := ino _ u.isLt (.inr live)
  have mode : inoMode m u.val = inoMode n u.val := fields 16 32 (by decide)
  obtain ⟨was,kind,index⟩ := desc k busy
  rw [Kernel.Proofs.Registry.file_kind,Kernel.Proofs.Registry.file_kind] at kind
  rw [Kernel.Proofs.Registry.file_obj,Kernel.Proofs.Registry.file_obj] at index
  have tag : ofKind n k.val = ofKind m k.val := BitVec.eq_of_toNat_eq kind
  have before := old.rows k was u (index.symm.trans obj) (fun z => live (fields.id.symm.trans z))
  unfold Row
  rw [← mode]
  constructor
  · intro reg
    have first := before.1 (tag.symm.trans reg)
    refine ⟨first.1,?_⟩
    rcases pos k busy reg u (index.symm.trans obj) with same | small
    · rw [same]
      exact first.2
    exact small
  exact fun dir => before.2 (tag.symm.trans dir)

theorem LiveTables.frame (old : LiveTables m) (fr : Frame ReadByte m n) : LiveTables n :=
  old.transport (Survive.of_agree (ReadMotion.ofFrame fr).agree) (survivorsOfReads fr)
    (fun k _ _ _ _ => .inl (rowRead fr k 16 64 (by decide)))

theorem LiveTables.framed : Framed LiveTables := by
  intro m n fr old
  apply old.frame
  apply fr.mono
  rintro p (hp | hp)
  · exact hp.records
  exact ⟨by omega,by omega⟩

theorem LiveTables.read (fs : RamfsInv FsRun.poolWords m) (h : ReadMotion m n)
    (old : LiveTables m) : LiveTables n := by
  apply old.transport (Survive.of_agree h.agree)
  · intro k busy
    rw [h.headers] at busy ⊢
    exact ⟨busy,rfl,rfl⟩
  intro k _ _ u obj
  rcases h.positions k u obj with same | bound
  · exact .inl same
  exact .inr (Nat.lt_of_le_of_lt (Nat.le_trans bound (fs.size u.val u.isLt)) (by decide))

theorem LiveTables.replyFrame : ReplyFrame LiveTables := by
  intro i m n fr old
  exact old.frame (fr.mono fun _ hp => onReads i hp)

theorem LiveTables.wakeFrame : WakeFrame LiveTables := by
  intro i m n fr old
  exact old.frame (wakeReads fr)

theorem LiveTables.scanFrame : ScanFrame LiveTables := by
  intro m n fr old
  have metadataEq : MetaAgree m n := MetaAgree.of_agreeOn (scanAgreement fr) (by simp [ramfsInvSupport])
  have cell (k : Description) : Inside (fun p => 0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x62a9f0)
      (ofileAddr k.val) 24 := by
    have base : (ofileAddr k.val).toNat = 0x211d60 + 24*k.val := FsRun.file_nat k.isLt
    exact ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩
  apply old.transport (Survive.of_agree metadataEq)
  · intro k busy
    have refs := LoaderSpan.word32 fr (ofileAddr k.val) (fun j h => (cell k).byte j (by omega))
    rw [FsRecovery.file_refs] at busy
    rw [FsRecovery.file_refs,Kernel.Proofs.Registry.file_kind,Kernel.Proofs.Registry.file_kind,
      Kernel.Proofs.Registry.file_obj,Kernel.Proofs.Registry.file_obj]
    exact ⟨fun z => busy ((congrArg UInt32.toNat refs).trans z),
      congrArg BitVec.toNat (fr.load (n := 32) ((cell k).sub 4 4 (by decide))),
      congrArg BitVec.toNat (fr.load (n := 32) ((cell k).sub 8 4 (by decide)))⟩
  exact fun k _ _ _ _ => .inl (fr.load (n := 64) ((cell k).sub 16 8 (by decide)))

end Kernel.Proofs.Direct.ProcessFiles.Regular
