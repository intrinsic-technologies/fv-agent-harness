import Kernel.Proofs.RegistryFirstUser
import Kernel.Proofs.RoleLoaderTopology
import Kernel.Proofs.RoleLoaderCalls
import Kernel.Proofs.RoleLoaderWrapper
import Kernel.Proofs.FsRunScans

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Direct KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure BootTables (count : Nat) (m : Ram) : Prop where
  roles : BootRoles m
  pipes : RoleLoader.PipeTables count m

def allocatePipe (m : Ram) (p : Nat) : Ram :=
  let r := PipeCreate.initPipe m p
  let w := PipeCreate.endpointMemory r p false 0x123ff98 (firstUnused r 0 128)
  PipeCreate.endpointMemory w p true 0x123ff9c (firstUnused w 0 128)

variable {m n : Ram} {s : TraceStates} {k count : Nat} {p : Fin 4}
  {x y : View} {ret : Addr}

theorem Loading.tables (h : Loading 3 m) : BootTables 0 m :=
  ⟨h.before_pipes.1,RoleLoader.PipeTables.start h.files h.files.boot_pipes⟩

theorem BootTables.frame (h : BootTables count m)
    (f : Frame (fun a => roleBytes a ∨ fileBytes a) m n) : BootTables count n :=
  ⟨h.roles.frame (f.mono fun _ => Or.inl),h.pipes.frame (f.mono fun _ => Or.inr)⟩

private theorem keep_end (m : Ram) (p j : Nat) (writer : Bool) (small : j < 128) :
    Frame (fun a => a.toNat < 0x211d60) m
      (FsRun.writeEnd m (Transport.openFileAddr FsRun.lm j) p writer) := by
  have := FsRun.file_nat small
  refine (FsRun.writeEnd_frame m p writer (by omega)).mono ?_
  intro a lo hit
  unfold Window at hit
  omega

theorem allocate_frame (h : FsRun.BootPipes p.val m) :
    PipeCreate.firstPipe m 0 16 = some p.val ∧
    Frame (fun a => a.toNat < 0x211d60) m (allocatePipe m p.val) ∧
    FsRun.BootPipes (p.val+1) (allocatePipe m p.val) := by
  obtain ⟨first,reader,writer,post⟩ := h.search p.isLt
  unfold allocatePipe
  dsimp only
  rw [reader,writer]
  refine ⟨first,?_,post⟩
  have header : Frame (fun a => a.toNat < 0x211d60) m (PipeCreate.initPipe m p.val) := by
    have bound := FsRun.pipe_nat (p := p.val) (by omega)
    refine (FsRun.writeHeader_frame m (a := Transport.pipeAddr FsRun.lm p.val) (by omega)).mono ?_
    intro a lo hit
    unfold Window at hit
    omega
  have save (u : Ram) (a : Addr) (v : BitVec 32) (lo : 0x123ff98 ≤ a.toNat)
      (hi : a.toNat ≤ 0x123ff9c) :
      Frame (fun q => q.toNat < 0x211d60) u (memStore u a v) :=
    Frame.afterWrite _ _ _ (Frame.refl _) (by omega) (by intros; omega)
  have rd := header.trans (keep_end _ p.val (2*p.val) false (by omega))
  have firstOut := rd.trans (save _ 0x123ff98 (BitVec.ofNat 32 (2*p.val)) (by decide) (by decide))
  have wr := firstOut.trans (keep_end _ p.val (2*p.val+1) true (by omega))
  exact wr.trans (save _ 0x123ff9c (BitVec.ofNat 32 (2*p.val+1)) (by decide) (by decide))

theorem BootTables.install (p : Fin 4) (h : BootTables p.val m)
    (keep : Frame (fun a => a.toNat < 0x211d60) m n) (alloc : FsRun.BootPipes (p.val+1) n) :
    BootTables (p.val+1) (RoleLoader.installEnds n p) := by
  have roles := h.roles.frame (keep.mono fun _ hp => by have := role_below hp; omega)
  exact ⟨roles.install p,h.pipes.install p (keep.mono fun _ hp =>
    (RoleLoader.descriptor_off hp).2) alloc⟩

theorem BootTables.allocate (p : Fin 4) (h : BootTables p.val m) :
    BootTables (p.val+1) (RoleLoader.installEnds (allocatePipe m p.val) p) :=
  let facts := allocate_frame (p := p) h.pipes.files
  h.install p facts.2.1 facts.2.2

theorem BootTables.first (h : BootTables 4 (s k).cpu.external)
    (first : Kernel.Proofs.Checked.FirstUser s k)
    (unreplaced : ∀ i : Fin 16, i.val < 3 → Transport.notReplaced FsRun.lm s k i)
    (root : (s k).cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (current : memLoad (s k).cpu.external 0x20d1f0 32 = 0)
    (page : UserMap.Mapped (s k).cpu.external 0 0x103ef0000)
    (tree : SlotMap.Holds (s k).cpu.external 0) :
    Transport.initialTopology FsRun.lm s k ∧ ProcessRun.Roles s k ∧
    FsRun.Channels s k (fun _ => false) := by
  have topo := h.pipes.topology first h.roles.fields h.roles.free.state root current page tree
  refine ⟨topo,?_,FsRun.channels_start topo first unreplaced⟩
  exact ProcessRun.Roles.from_loader first h.roles.fields h.roles.free.state (unreplaced 0 (by decide))

end Kernel.Proofs.Registry
