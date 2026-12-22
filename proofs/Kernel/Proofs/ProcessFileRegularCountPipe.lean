import Kernel.Proofs.ProcessFileRegularCountRelease
import Kernel.Proofs.ProcessFileRegularCountMode
import Kernel.Proofs.ProcessFileBlocksPipeRow
import Kernel.Proofs.FsSyscallPipe2Final

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessView.Files (Description Inode)
open Direct.ProcessRun (fieldAddr field_nat)
open ProcessFilePool.Accounting (Same)
open SlotModel.FsRun.Pipe2 (allocRam alloc_first alloc_second alloc_other refs_load installed_shared)
open SlotModel.FsRecovery.Close (same_file)
open RunGuardCold.Fresh (PipeEdit Pipe2Keep keep_alloc keep_installed CallerPrivate)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

private theorem pipeInstall {i : Fin 16} {m n : Ram} (edit : PipeEdit i m n)
    (old : account m) : account n := by
  have fs := edit.metadata
  rcases edit with fr | ⟨a,q,j,k,d,f,a0,a1,f0,f1,pre,ne,_,_,_,_,_,freeJ,freeK,post⟩
  · exact framed fr old
  have high (u : Nat) (hi : u < 256) : Same m n u := by
    apply Same.slot hi
    apply fs.mono
    intro p hp
    have := inodeAddr_bounds hi
    unfold Window at hp
    exact .inr ⟨by omega,by omega⟩
  have mid : Frame (Pipe2Keep i) a
      (SlotModel.FsRun.Pipe2.installed (allocRam a q.val j.val k.val) i d.val f.val a0 a1 f0 f1) :=
    (keep_alloc q.isLt j.isLt k.isLt).trans (keep_installed a0 a1 f0 f1 d.isLt f.isLt)
  have words (v : Fin 16) {off : Nat} (choice : off = 688 ∨ off = 724) :
      memLoad n (fieldAddr v off) 32 = memLoad m (fieldAddr v off) 32 := by
    let own := Window (0x20d210 + 912*v.val + off) 4
    have recs : ∀ p, own p → FsRun.Records p := by
      intro p hp
      unfold own Window at hp
      unfold FsRun.Records
      omega
    have area : Frame own m n := by
      refine (pre.mono recs).trans ((mid.mono ?_).trans (post.mono recs))
      intro p hp
      refine ⟨(recs p hp).input,.inl ?_,?_⟩
      · unfold own Window at hp
        omega
      unfold CallerPrivate Window
      unfold own Window at hp
      by_cases eq : v.val ≤ i.val <;> omega
    apply area.load
    unfold Inside own Window
    rw [field_nat v (by omega)]
    exact ⟨by omega,by omega,fun _ lo hi => ⟨lo,hi⟩⟩
  have before : Frame FsRun.TableBytes m a := pre.mono fun _ hp => hp.records
  have files (u : Inode) : desc n u = desc m u := by
    funext r
    have after : openFile n r = openFile (allocRam a q.val j.val k.val) r := by
      rw [FsRun.TableBytes.ofile (post.mono fun _ hp => hp.records) r]
      exact same_file (installed_shared a0 a1 f0 f1 d.isLt f.isLt) r
    rw [descNat,descNat,after]
    by_cases left : r = j
    · subst r
      rw [alloc_first q.isLt j.isLt k.isLt (fun e => ne (Fin.ext e).symm),refs_load,freeJ]
      simp
    by_cases right : r = k
    · subst r
      rw [alloc_second q.isLt k.isLt,refs_load,freeK]
      simp
    rw [alloc_other q.isLt j.isLt k.isLt r (fun h => left (Fin.ext h))
      (fun h => right (Fin.ext h)),FsRun.TableBytes.ofile before]
  refine kept old (fun _ h => (high _ h).2) (fun _ h => (high _ h).1) files ?_
  refine sameDirs ?_ (fun v => words v (.inr rfl))
  intro v
  unfold active SlotModel.Schedule.stateWord
  rw [words v (.inl rfl)]

theorem pipeBoth [Kernel.Proofs.NetworkConfig] (answer : AfterAnswer both) : CallRow both (fun nr => nr = 27) := by
  refine pipe2Account readBoth ?_ replyBoth answer
  intro i m n edit old
  refine ⟨pipeInstall edit old.1,?_⟩
  intro u high free
  refine viaPrefix u (edit.metadata.mono ?_) old.2 high free
  intro q hq
  have := inodeAddr_bounds u.isLt
  unfold prefixBytes Window at hq
  exact .inr ⟨by omega,by omega⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
