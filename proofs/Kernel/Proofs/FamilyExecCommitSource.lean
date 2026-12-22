import Kernel.Proofs.FamilyExecCommitSize
import Kernel.Proofs.FamilyExecCommitCalls
import Kernel.Proofs.RoleLoaderExecInodeSource
import Kernel.Proofs.ProcRecoveryLoadCaller
import Kernel.Proofs.FsRecoverySlice

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Direct.FsRun (RuntimeTables TableBytes poolWords)
open SlotModel.FsRecovery.Close (Exit SweepSizes fixed_low fixed_high)
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {i : Fin 16} {rs : Direct.ProcessRun.Regs}
  {m m' m₀ : Ram} {x y z t u : View} {n : Nat}

def ExecCommitBytes (p : Addr) : Prop :=
  Window 0x210b10 0x1110 p ∨ ProcRecovery.scratch p ∨ Window 0x123fea0 0x80 p

theorem execPushFrame (m : Ram) (ret : Addr) :
    Frame ExecCommitBytes m (memStore m 0x123fe98 ret) := by
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  intro p hp lo hi
  unfold ExecCommitBytes ProcRecovery.scratch Window at hp
  simp only [BitVec.reduceToNat] at lo hi
  omega

theorem ImageAt.frame (h : ImageAt i z t) (call : SweepAt i x y)
    (out : Exit y true 0x123fe98 0x201c26 i poolWords z) :
    Frame ExecCommitBytes x.ram t.ram := by
  have before : Frame ExecCommitBytes x.ram y.ram := by
    rw [call.ram]
    exact execPushFrame _ _
  rw [h.ram]
  refine (before.trans ((out.effect.frame execSweepRoom).mono ?_)).trans (execPushFrame _ _)
  intro p hp
  rcases hp with args | scratch | stack
  · unfold Window at args
    exact fixed_low execSweepRoom (.inr (by omega)) (by omega)
  · unfold ProcRecovery.scratch Window at scratch
    refine ⟨.inl ?_,.inr (by omega),fun _ => .inr (by omega),.inr (by omega),
      fun _ => .inr (by omega)⟩
    simp only [BitVec.reduceToNat]
    omega
  · unfold Window at stack
    exact fixed_high execSweepRoom (by simp only [BitVec.reduceToNat]; omega)

theorem sizes_of_table (fr : Frame TableBytes m m') : SweepSizes m m' := by
  intro k hk
  have := inodeAddr_bounds hk
  have off : (inodeAddr k + 8).toNat = (inodeAddr k).toNat + 8 :=
    fieldAddr_toNat hk (c := 8) (by decide)
  left
  unfold inoSize
  refine (fr.load ⟨by omega,by omega,fun _ lo hi => .inl (.inr ⟨by omega,by omega⟩)⟩).symm

theorem execPushSizes (m : Ram) (ret : Addr) :
    SweepSizes m (memStore m 0x123fe98 ret) :=
  sizes_of_table ((execCallFrame _ _).mono fun _ => TableBytes.records)

theorem ImageAt.sizes (h : ImageAt i z t) (call : SweepAt i x y)
    (out : Exit y true 0x123fe98 0x201c26 i poolWords z) : SweepSizes x.ram t.ram := by
  have before : SweepSizes x.ram y.ram := by
    rw [call.ram]
    exact execPushSizes _ _
  rw [h.ram]
  exact (before.trans (out.effect.sizes execSweepRoom)).trans (execPushSizes _ _)

theorem execUnmapFrame (h : RoleLoader.ElfCall i 0x123fe40 0x201c36 t u) :
    Frame ExecCommitBytes t.ram u.ram := by
  apply h.frame.mono
  intro p hp
  have leaf := (SlotInit.bounds i 3 (by decide)).1
  unfold RoleLoader.OutsideUnmap UserMap.leaves Window
  rw [UserMap.count_nat]
  simp only [BitVec.reduceToNat]
  unfold ExecCommitBytes ProcRecovery.scratch Window at hp
  omega

theorem execUnmapTable (h : RoleLoader.ElfCall i 0x123fe40 0x201c36 t u) :
    Frame TableBytes t.ram u.ram := by
  apply h.frame.mono
  intro p hp
  have high := (TableBytes.records hp).2
  have leaf := (SlotInit.bounds i 3 (by decide)).1
  unfold RoleLoader.OutsideUnmap UserMap.leaves Window
  rw [UserMap.count_nat]
  simp only [BitVec.reduceToNat]
  refine ⟨by omega,by omega,?_⟩
  rcases hp with (hp|hp) | ⟨q,hp⟩ | ⟨j,hp⟩ | ⟨v,hp⟩
  all_goals first | omega | (unfold Window at hp; omega)

structure ExecLoadData (m : Ram) (n : Nat) : Prop where
  bound : n < 256
  ordinary : n ≠ 2
  ino : memLoad m (0x123fec0 + 4) 32 = BitVec.ofNat 32 n
  kind : elfSrcKind m 0x123fec0 ≠ 0
  size : elfSrcSize m 0x123fec0 = inoSize m n ∨ inoSize m n = 0
  valid : ExecPre.ExecValidated m

theorem ExecLoadData.ofReady (h : ExecPre.Ready i rs m₀ x)
    (src : ExecPre.InodeSource x.ram n) (ordinary : n ≠ 2) : ExecLoadData x.ram n := by
  obtain ⟨bound,kind,ino,_,size⟩ := src
  refine ⟨bound,ordinary,ino,?_,.inl ?_,h.valid⟩
  · unfold elfSrcKind
    rw [kind]
    decide
  · rw [BitVec.add_comm (0x222ae8 : Addr),size_addr n] at size
    exact size

theorem ExecLoadData.frame (h : ExecLoadData m n) (fr : Frame ExecCommitBytes m m')
    (sizes : SweepSizes m m') : ExecLoadData m' n := by
  have src : Frame (Window (0x123fec0 : Addr).toNat 24) m m' := by
    apply fr.mono
    intro p hp
    right; right
    unfold Window at hp ⊢
    simp only [BitVec.reduceToNat] at hp
    omega
  have sz := ProcRecovery.size_frame src (by decide) (by decide)
  have area : Inside (Window (0x123fec0 : Addr).toNat 24) 0x123fec0 24 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  refine ⟨h.bound,h.ordinary,(src.load (n := 32) (area.sub 4 4 (by decide))).trans h.ino,
    ?_,?_,?_⟩
  · have eq : elfSrcKind m' 0x123fec0 = elfSrcKind m 0x123fec0 := by
      unfold elfSrcKind
      exact src.load ⟨by decide,by decide,fun _ lo hi => ⟨lo,by omega⟩⟩
    rw [eq]
    exact h.kind
  · rcases sizes n h.bound with eq | zero
    · rw [sz,← eq]
      exact h.size
    · exact .inr zero
  · unfold ExecPre.ExecValidated
    rw [sz]
    refine ProcRecovery.validated_frame h.valid (fr.mono fun _ hp => .inr (.inl hp))
      (fr.mono ?_) (by decide) (by decide)
    intro p hp
    right; right
    unfold Window at hp ⊢
    simp only [BitVec.reduceToNat] at hp
    omega

theorem ImageAt.loadData (h : ImageAt i z t) (call : SweepAt i x y)
    (out : Exit y true 0x123fe98 0x201c26 i poolWords z) (src : ExecLoadData x.ram n) :
    ExecLoadData t.ram n :=
  src.frame (h.frame call out) (h.sizes call out)

theorem ExecLoadData.unmap (src : ExecLoadData t.ram n)
    (h : RoleLoader.ElfCall i 0x123fe40 0x201c36 t u) : ExecLoadData u.ram n :=
  src.frame (execUnmapFrame h) (sizes_of_table (execUnmapTable h))

theorem ExecLoadData.readSource (src : ExecLoadData m n) (tables : RuntimeTables w m)
    (io : DwordCompare.Write.Resources m) :
    ∀ y : View, y.ram = m → SlotModel.FsRun.Read.Source w y n := by
  intro y eq
  subst m
  exact ⟨src.bound,src.ordinary,tables.boot.fs,tables.boot.key,io.pool,tables.boot.pool⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
