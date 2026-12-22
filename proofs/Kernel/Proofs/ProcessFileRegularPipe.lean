import Kernel.Proofs.ProcessFileRegularReply
import Kernel.Proofs.ProcessFileBlocksPipeRow
import Kernel.Proofs.FsSyscallPipe2Final
import Kernel.Proofs.RegistryFileTables

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessView.Files (Description)
open SlotModel.DwordCompare.Write (position)
open SlotModel.FsRun.Pipe2 (allocRam midRam hdrRam alloc_first alloc_second alloc_other
  header_frame row_frame installed_shared)
open SlotModel.FsRecovery.Close (same_file)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

private theorem allocationFrame (a : Ram) (q : Fin 16) (j k r : Description)
    (left : r.val ≠ j.val) (right : r.val ≠ k.val) :
    Frame (Window (0x211d60 + 24*r.val) 24) a (allocRam a q.val j.val k.val) := by
  let bytes := Window (0x211d60 + 24*r.val) 24
  have header : Frame bytes a (hdrRam a q.val) := by
    refine (header_frame (m := a) q.isLt).mono ?_
    intro p hp hit
    unfold bytes Window at hp
    unfold Window at hit
    omega
  have first : Frame bytes a (midRam a q.val j.val) := by
    unfold midRam
    refine Frame.afterWrite _ _ _ (header.trans ((row_frame j.isLt false).mono ?_))
      (by decide) ?_
    · intro p hp hit
      unfold bytes Window at hp
      unfold Window at hit
      omega
    intro p hp lo hi
    unfold bytes Window at hp
    simp only [BitVec.reduceToNat] at lo hi
    omega
  change Frame bytes a _
  unfold allocRam
  refine Frame.afterWrite _ _ _ (first.trans ((row_frame k.isLt true).mono ?_))
    (by decide) ?_
  · intro p hp hit
    unfold bytes Window at hp
    unfold Window at hit
    omega
  intro p hp lo hi
  unfold bytes Window at hp
  simp only [BitVec.reduceToNat] at lo hi
  omega

theorem pipeHandler [Kernel.Proofs.NetworkConfig] (answer : AfterAnswer Tables) : Handler (fun nr => nr = 27) := by
  refine pipe2Account (P := Tables) Tables.framed ?_ Tables.replyFrame answer
  intro i m n edit old
  have eq : MetaAgree m n := by
    apply MetaAgree.of_agreeOn (reads := ramfsInvSupport) _ (by simp [ramfsInvSupport])
    exact FsRun.metadata_agreement edit.metadata
  rcases edit with fr | ⟨a,q,j,k,d,f,a0,a1,f0,f1,pre,ne,_,_,_,_,_,_,_,post⟩
  · exact Tables.framed fr old
  constructor
  · intro u live
    rw [← eq.id u.isLt] at live
    unfold Node
    rw [← eq.mode u.isLt,← eq.size u.isLt]
    exact old.nodes u live
  intro r busy u obj
  have after : openFile n r = openFile (allocRam a q.val j.val k.val) r := by
    rw [FsRun.TableBytes.ofile (post.mono fun _ hp => hp.records) r]
    exact same_file (installed_shared a0 a1 f0 f1 d.isLt f.isLt) r
  have pipeTag (h : (openFile n r).kind = 3 ∨ (openFile n r).kind = 4) : Row n r u := by
    rw [Kernel.Proofs.Registry.file_kind] at h
    constructor
    · intro reg
      rw [reg] at h
      exact absurd h (by decide)
    intro dir
    rw [dir] at h
    exact absurd h (by decide)
  by_cases left : r = j
  · subst r
    apply pipeTag
    rw [after,alloc_first q.isLt j.isLt k.isLt (fun e => ne (Fin.ext e).symm)]
    exact .inl rfl
  by_cases right : r = k
  · subst r
    apply pipeTag
    rw [after,alloc_second q.isLt k.isLt]
    exact .inr rfl
  have nrj : r.val ≠ j.val := fun e => left (Fin.ext e)
  have nrk : r.val ≠ k.val := fun e => right (Fin.ext e)
  let bytes := Window (0x211d60 + 24*r.val) 24
  have recs : ∀ p, bytes p → FsRun.Records p := by
    intro p hit
    unfold bytes Window at hit
    exact ⟨by omega,by omega⟩
  have whole : Frame bytes m n := by
    refine (pre.mono recs).trans ((allocationFrame a q j k r nrj nrk).trans
      (((installed_shared a0 a1 f0 f1 d.isLt f.isLt).mono ?_).trans (post.mono recs)))
    intro p hit
    change Window (0x211d60 + 24*r.val) 24 p at hit
    unfold Window at hit
    exact ⟨by omega,by omega⟩
  have area : Inside bytes (ofileAddr r.val) 24 := by
    have addr : (ofileAddr r.val).toNat = 0x211d60 + 24*r.val := FsRun.file_nat r.isLt
    unfold Inside
    rw [addr]
    exact ⟨by omega,by omega,fun _ lo hi => ⟨lo,hi⟩⟩
  have key : ofObj n r.val = ofObj m r.val := whole.load (n := 32) (area.sub 8 4 (by decide))
  have kind : ofKind n r.val = ofKind m r.val := whole.load (n := 32) (area.sub 4 4 (by decide))
  have pos : position n r = position m r := whole.load (n := 64) (area.sub 16 8 (by decide))
  have before : Frame FsRun.TableBytes m a := pre.mono fun _ hp => hp.records
  rw [after,alloc_other q.isLt j.isLt k.isLt r nrj nrk,FsRun.TableBytes.ofile before] at busy
  rw [key] at obj
  unfold Row
  rw [kind,← eq.mode u.isLt,pos]
  exact old.rows r busy u obj

end Kernel.Proofs.Direct.ProcessFiles.Regular
