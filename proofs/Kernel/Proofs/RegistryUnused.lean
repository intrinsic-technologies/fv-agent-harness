import Kernel.Proofs.RegistryTopology

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Direct KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def unusedBytes (k : Nat) (a : Addr) : Prop :=
  (0x211d60 + 24*(2*k) ≤ a.toNat ∧ a.toNat < 0x212960) ∨
  (0x212960 + 4120*k ≤ a.toNat ∧ a.toNat < 0x222ae0)

def UnusedRows (k : Nat) (m : Ram) : Prop :=
  ∀ a, unusedBytes k a → peek m a = some 0

variable {k j : Nat} {a : Addr} {m n : Ram} {p : Fin 4}

theorem unused_files (h : unusedBytes k a) : fileBytes a := by
  right
  unfold unusedBytes at h
  omega

theorem EmptyFiles.unused (h : EmptyFiles m) : UnusedRows 0 m :=
  fun _ hp => h _ (unused_files hp)

theorem UnusedRows.frame (h : UnusedRows k m) (f : Frame (unusedBytes k) m n) :
    UnusedRows k n :=
  fun a ha => (f a ha).trans (h a ha)

theorem UnusedRows.mono (h : UnusedRows k m) (le : k ≤ j) : UnusedRows j m := by
  intro a ha
  apply h
  unfold unusedBytes at ha ⊢
  omega

theorem UnusedRows.zero (h : UnusedRows k m) (ha : Inside (unusedBytes k) a 4) :
    memLoad m a 32 = 0 := by
  have word : BusMemory.ValueAt m a 0#32 := by
    intro i hi
    rw [h _ (ha.byte i hi)]
    simp [storedByte]
  exact word.ram rfl

theorem UnusedRows.kind (h : UnusedRows k m) (i : Fin 128) (free : 2*k ≤ i.val) :
    memLoad m (Transport.openFileAddr FsRun.lm i.val + 4) 32 = 0 := by
  have := FsRun.file_nat i.isLt
  apply h.zero
  refine Inside.plus (k := 4) (by omega) (by omega) ?_
  intro a lo hi
  exact .inl ⟨by omega,by omega⟩

theorem UnusedRows.readers (h : UnusedRows k m) (i : Fin 16) (free : k ≤ i.val) :
    memLoad m (Transport.pipeAddr FsRun.lm i.val + 4) 32 = 0 := by
  have := FsRun.pipe_nat i.isLt
  apply h.zero
  refine Inside.plus (k := 4) (by omega) (by omega) ?_
  intro a lo hi
  exact .inr ⟨by omega,by omega⟩

theorem UnusedRows.writers (h : UnusedRows k m) (i : Fin 16) (free : k ≤ i.val) :
    memLoad m (Transport.pipeAddr FsRun.lm i.val + 8) 32 = 0 := by
  have := FsRun.pipe_nat i.isLt
  apply h.zero
  refine Inside.plus (k := 8) (by omega) (by omega) ?_
  intro a lo hi
  exact .inr ⟨by omega,by omega⟩

theorem unused_endpoint (m : Ram) (p : Fin 4) (j : Nat) (writer : Bool) (le : j ≤ 2*p.val+1) :
    Frame (unusedBytes (p.val+1)) m
      (FsRun.writeEnd m (Transport.openFileAddr FsRun.lm j) p.val writer) := by
  have := FsRun.file_nat (j := j) (by omega)
  refine (FsRun.writeEnd_frame m p.val writer (by omega)).mono ?_
  intro a ha hit
  unfold unusedBytes at ha
  unfold Window at hit
  omega

theorem unused_allocate (p : Fin 4) (h : FsRun.BootPipes p.val m) :
    Frame (unusedBytes (p.val+1)) m (allocatePipe m p.val) := by
  obtain ⟨_,reader,writer,_⟩ := h.search p.isLt
  unfold allocatePipe
  dsimp only
  rw [reader,writer]
  have header : Frame (unusedBytes (p.val+1)) m (PipeCreate.initPipe m p.val) := by
    have := FsRun.pipe_nat (p := p.val) (by omega)
    refine (FsRun.writeHeader_frame m (a := Transport.pipeAddr FsRun.lm p.val) (by omega)).mono ?_
    intro a ha hit
    unfold Window at hit
    unfold unusedBytes at ha
    omega
  have save (u : Ram) (a : Addr) (v : BitVec 32) (lo : 0x123ff98 ≤ a.toNat)
      (hi : a.toNat ≤ 0x123ff9c) :
      Frame (unusedBytes (p.val+1)) u (memStore u a v) := by
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro q hq low _
    have := file_bounds (unused_files hq)
    omega
  have rd := header.trans (unused_endpoint _ p (2*p.val) false (by omega))
  have firstOut := rd.trans (save _ 0x123ff98 (BitVec.ofNat 32 (2*p.val)) (by decide) (by decide))
  have wr := firstOut.trans (unused_endpoint _ p (2*p.val+1) true (by omega))
  exact wr.trans (save _ 0x123ff9c (BitVec.ofNat 32 (2*p.val+1)) (by decide) (by decide))

theorem UnusedRows.install (h : UnusedRows k m) (p : Fin 4) :
    UnusedRows k (RoleLoader.installEnds m p) := by
  refine h.frame ((RoleLoader.installEnds_frame _ _).mono ?_)
  intro a ha hit
  have := RoleLoader.descriptor_off hit
  unfold unusedBytes at ha
  omega

theorem UnusedRows.allocate (p : Fin 4) (h : UnusedRows p.val m) (pipes : FsRun.BootPipes p.val m) :
    UnusedRows (p.val+1) (RoleLoader.installEnds (allocatePipe m p.val) p) :=
  ((h.mono (Nat.le_succ _)).frame (unused_allocate p pipes)).install p

structure BootFiles (k : Nat) (m : Ram) : Prop extends BootTables k m where
  unused : UnusedRows k m

theorem Loading.boot_files (h : Loading 3 m) : BootFiles 0 m :=
  ⟨h.tables,h.files.unused⟩

theorem BootFiles.frame (h : BootFiles k m) (f : Frame (fun a => roleBytes a ∨ fileBytes a) m n) :
    BootFiles k n :=
  ⟨h.toBootTables.frame f,h.unused.frame (f.mono fun _ ha => .inr (unused_files ha))⟩

theorem BootFiles.allocate (p : Fin 4) (h : BootFiles p.val m) :
    BootFiles (p.val+1) (RoleLoader.installEnds (allocatePipe m p.val) p) :=
  ⟨h.toBootTables.allocate p,h.unused.allocate p h.pipes.files⟩

end Kernel.Proofs.Registry
