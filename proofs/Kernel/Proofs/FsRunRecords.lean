import Kernel.Proofs.FsRunTables
import Kernel.Proofs.FsRunEdges

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.Guarantees.Transport Kernel.Proofs.SymbolRegions

def Records (p : Addr) := 0x20d000 ≤ p.toNat ∧ p.toNat < 0x629300

def TableBytes (p : Addr) := Metadata p ∨
  (∃ i : Fin 16, Window (0x20d210 + 912*i.val + 776) 128 p) ∨
  (∃ j : Fin 128, Window (0x211d60 + 24*j.val) 12 p) ∨
  (∃ q : Fin 16, Window (0x212960 + 4120*q.val) 20 p)

variable {m n : Ram} {w : InitialWorld} {a : Addr}

theorem Records.input (h : Records a) : Inputs a := by
  unfold Records at h
  by_cases low : a.toNat < 0x20d210
  · exact .inr (.inr (.inl ⟨h.1,low⟩))
  · exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

theorem TableBytes.records (h : TableBytes a) : Records a := by
  unfold Records
  rcases h with (h|h) | ⟨i,h⟩ | ⟨j,h⟩ | ⟨q,h⟩
  all_goals first | omega | (unfold Window at h; omega)

theorem TableBytes.fd (i : Fin 16) (d : Fin 32) :
    Inside TableBytes (fdAddr lm i d) 4 := by
  unfold Inside
  rw [FsRecovery.descriptor_nat]
  exact ⟨by omega,by omega,fun _ l u => .inr (.inl ⟨i,by unfold Window; omega⟩)⟩

theorem TableBytes.file (j : Fin 128) :
    Inside TableBytes (openFileAddr lm j.val) 12 := by
  unfold Inside
  rw [file_nat j.isLt]
  exact ⟨by omega,by omega,fun _ l u => .inr (.inr (.inl ⟨j,l,u⟩))⟩

theorem TableBytes.pipe (q : Fin 16) :
    Inside TableBytes (pipeAddr lm q.val) 20 := by
  unfold Inside
  rw [pipe_nat q.isLt]
  exact ⟨by omega,by omega,fun _ l u => .inr (.inr (.inr ⟨q,l,u⟩))⟩

theorem TableBytes.channels (f : Frame TableBytes m n) : SameChannels m n := by
  constructor
  · exact fun i d => (LoaderSpan.word32 f _ (TableBytes.fd i d).byte).symm
  · exact fun j => (LoaderSpan.word32 f _ fun l hl => (TableBytes.file j).byte l (by omega)).symm
  · exact fun j => (LoaderSpan.word32 f _ ((TableBytes.file j).sub 4 4 (by decide)).byte).symm
  · exact fun j => (LoaderSpan.word32 f _ ((TableBytes.file j).sub 8 4 (by decide)).byte).symm
  · intro q
    have area := TableBytes.pipe ⟨q.val,by omega⟩
    exact (LoaderSpan.word32 f _ fun l hl => area.byte l (by omega)).symm

theorem TableBytes.ofile (f : Frame TableBytes m n) (j : Fin 128) :
    openFile n j = openFile m j := by
  have area := TableBytes.file j
  rw [file_read,file_read]
  congr 1
  · have word := area.sub 0 4 (by decide)
    rw [show openFileAddr lm j.val + BitVec.ofNat 64 0 = openFileAddr lm j.val from BitVec.add_zero _] at word
    exact congrArg BitVec.toNat (f.load (n := 32) word)
  · exact congrArg BitVec.toNat (f.load (n := 32) (area.sub 4 4 (by decide)))
  · exact congrArg BitVec.toNat (f.load (n := 32) (area.sub 8 4 (by decide)))

theorem TableBytes.header (f : Frame TableBytes m n) (q : Fin 16) :
    pipeHeader n q = pipeHeader m q := by
  have area := TableBytes.pipe q
  simp only [Linked.pipeHeader_eq,linked_pipe]
  rw [f.load (n := 32) (area.sub 0 4 (by decide)),f.load (n := 32) (area.sub 4 4 (by decide)),
      f.load (n := 32) (area.sub 8 4 (by decide)),f.load (n := 32) (area.sub 12 4 (by decide)),
      f.load (n := 32) (area.sub 16 4 (by decide))]

theorem RuntimeTables.fields (h : RuntimeTables w m) (f : Frame TableBytes m n)
    (keep : ∀ a : Addr, 0x20d210 ≤ a.toNat → a.toNat < 0x222ae0 →
      (peek m a).isSome → (peek n a).isSome) : RuntimeTables w n := by
  have same := TableBytes.channels f
  have fd (i : Fin 16) (d : Fin 32) :
      ramReadU16 m (fdAddr lm i d) = ramReadU16 n (fdAddr lm i d) := by
    rw [fd_low,fd_low,same.fd]
  have tables : FdTables n := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · have bounds : ∀ r ∈ fdInvSupport, 0x20d210 ≤ r.start ∧ r.start + r.size ≤ 0x222ae0 :=
        by decide +kernel
      intro r hr j hj
      have := bounds r hr
      exact keep _ (by rw [addr_nat (by omega)]; omega) (by rw [addr_nat (by omega)]; omega)
        (h.files.present r hr j hj)
    · intro i d
      rw [slot_read,← fd,← slot_read]
      exact h.files.slots i d
    · intro j; rw [TableBytes.ofile f]; exact h.files.objects j
    · intro q; rw [TableBytes.header f]; exact h.files.pipes q
    · intro i hi j; rw [TableBytes.ofile f]; exact h.files.fileExclusion i hi j
  have metadata : Frame Metadata m n := f.mono fun _ => .inl
  refine ⟨h.boot.tables metadata tables,h.dir.metadata metadata,tables,h.balanced.frame fd same.refs,
    h.ends.keep ?_ ?_⟩
  · intro j; rw [TableBytes.ofile f]; exact ⟨Iff.rfl,rfl,rfl⟩
  · intro q; rw [TableBytes.header f]; exact ⟨rfl,rfl,rfl⟩

theorem RuntimeTables.frame (h : RuntimeTables w m) (f : Frame Records m n) :
    RuntimeTables w n := by
  refine h.fields (f.mono fun _ => TableBytes.records) ?_
  intro p lo hi hp
  rw [f p ⟨by omega,by omega⟩]
  exact hp

end Kernel.Proofs.Direct.FsRun
