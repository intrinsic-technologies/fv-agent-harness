import Kernel.Proofs.FsRunRecords

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {m n : Ram}

theorem file_effect (files : FdTables m) (balanced : Balanced m) (ends : Ends m)
    (same : SameChannels m n) (objects : ∀ j, openFile n j = openFile m j)
    (pipes : ∀ q, pipeHeader n q = pipeHeader m q) (pr : Present n) :
    FdTables n ∧ Balanced n ∧ Ends n ∧ SameChannels m n := by
  have fd (i : Fin 16) (d : Fin 32) :
      ramReadU16 m (fdAddr lm i d) = ramReadU16 n (fdAddr lm i d) := by
    rw [fd_low,fd_low,same.fd]
  refine ⟨⟨Registry.fd_present pr,?_,?_,?_,?_⟩,balanced.frame fd same.refs,
    ends.keep ?_ ?_,same⟩
  · intro i d
    rw [slot_read,← fd,← slot_read]
    exact files.slots i d
  · intro j; rw [objects]; exact files.objects j
  · intro q; rw [pipes]; exact files.pipes q
  · intro i hi j; rw [objects]; exact files.fileExclusion i hi j
  · intro j; rw [objects]; exact ⟨Iff.rfl,rfl,rfl⟩
  · intro q; rw [pipes]; exact ⟨rfl,rfl,rfl⟩

theorem file_tables (files : FdTables m) (balanced : Balanced m) (ends : Ends m)
    (fr : Frame TableBytes m n) (pr : Present n) :
    FdTables n ∧ Balanced n ∧ Ends n ∧ SameChannels m n :=
  file_effect files balanced ends (TableBytes.channels fr)
    (TableBytes.ofile fr) (TableBytes.header fr) pr

theorem SameChannels.of_files (fr : Frame Registry.fileBytes m n) : SameChannels m n := by
  constructor
  · exact fun i d => (LoaderSpan.word32 fr _ (Registry.fd_inside i d).byte).symm
  · exact fun j => (LoaderSpan.word32 fr _ fun l hl => (Registry.ofile_inside j).byte l (by omega)).symm
  · exact fun j => (LoaderSpan.word32 fr _ ((Registry.ofile_inside j).sub 4 4 (by decide)).byte).symm
  · exact fun j => (LoaderSpan.word32 fr _ ((Registry.ofile_inside j).sub 8 4 (by decide)).byte).symm
  · intro q
    have area := Registry.pipe_inside ⟨q.val,by omega⟩
    exact (LoaderSpan.word32 fr _ fun l hl => area.byte l (by omega)).symm

theorem file_headers (fr : Frame Registry.fileBytes m n) :
    (∀ j, openFile n j = openFile m j) ∧ (∀ q, pipeHeader n q = pipeHeader m q) := by
  constructor
  · intro j
    have area := Registry.ofile_inside j
    rw [file_read,file_read]
    congr 1
    · have word := area.sub 0 4 (by decide)
      rw [show openFileAddr lm j.val + BitVec.ofNat 64 0 = openFileAddr lm j.val from BitVec.add_zero _] at word
      exact congrArg BitVec.toNat (fr.load (n := 32) word)
    · exact congrArg BitVec.toNat (fr.load (n := 32) (area.sub 4 4 (by decide)))
    · exact congrArg BitVec.toNat (fr.load (n := 32) (area.sub 8 4 (by decide)))
  · intro q
    have area := Registry.pipe_inside q
    simp only [Linked.pipeHeader_eq,linked_pipe]
    rw [fr.load (n := 32) (area.sub 0 4 (by decide)),fr.load (n := 32) (area.sub 4 4 (by decide)),
        fr.load (n := 32) (area.sub 8 4 (by decide)),fr.load (n := 32) (area.sub 12 4 (by decide)),
        fr.load (n := 32) (area.sub 16 4 (by decide))]

theorem file_fields (files : FdTables m) (balanced : Balanced m) (ends : Ends m)
    (fr : Frame Registry.fileBytes m n) (pr : Present n) :
    FdTables n ∧ Balanced n ∧ Ends n ∧ SameChannels m n := by
  exact file_effect files balanced ends (.of_files fr) (file_headers fr).1 (file_headers fr).2 pr

theorem Ends.of_files (ends : Ends m) (fr : Frame Registry.fileBytes m n) : Ends n := by
  obtain ⟨objects,pipes⟩ := file_headers fr
  refine ends.keep ?_ ?_
  · intro j; rw [objects]; exact ⟨Iff.rfl,rfl,rfl⟩
  · intro q; rw [pipes]; exact ⟨rfl,rfl,rfl⟩

theorem records_of_files {p : Addr} (hp : Registry.fileBytes p) : Records p := by
  unfold Records
  rcases hp with ⟨i,h⟩ | h
  · unfold Window at h
    omega
  · omega

end Kernel.Proofs.Direct.FsRun
