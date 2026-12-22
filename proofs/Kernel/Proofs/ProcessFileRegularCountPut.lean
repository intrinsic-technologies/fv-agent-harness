import Kernel.Proofs.ProcessFileRegularCountUnlink
import Kernel.Proofs.ProcessFileRegularCountRelease

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.SymbolRegions
open SlotModel.FsRecovery.Close
open Direct.FsRecovery.Inode (Effects saved)
open Direct.ProcessRun (fieldAddr field_nat)
open SlotModel.ProcessRun (DirectoryDone cwd dropCwd exit_room)
open SlotModel.FaultDispatch (ExitStack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {m n : Ram} {s bp bx : Addr} {words i : Nat}

theorem offType {a len : Nat} (fr : RamWriteFrame m n [⟨a,len⟩])
    (sep : a + len ≤ 0x222ae0 ∨ 0x4292e0 ≤ a) (old : vacant m) : vacant n := by
  intro u high empty
  have := inodeAddr_bounds u.isLt
  refine viaPrefix u ?_ old high empty
  intro p hp
  apply fr.outside
  simp only [outside_cons,outside_nil]
  unfold prefixBytes Window at hp
  omega

theorem saveType (room : Direct.FsRecovery.Inode.Stack s) (dest : Addr) (old : vacant m) :
    vacant (saved m s dest) := by
  have := room.prev
  unfold Direct.FsRecovery.Inode.Stack at room
  exact offType (Direct.FsRecovery.Inode.saved_frame room m dest) (.inr (by omega)) old

theorem inodeType (hi : i < 256) (room : Room s 16) (dest : Addr)
    (effect : Effects words i (saved (decInode m i) s dest) (s-8) bp n)
    (ram : n = SlotModel.FsRecovery.Inode.output (saved (decInode m i) s dest) (s-8) bp i)
    (old : vacant m) : vacant n := by
  refine afterInodePut hi ((Room.next (n := 8) room).inode (by decide)) effect ram
    (saveType (room.inode (by decide)) dest ?_)
  intro u high free
  have ref := refsOffset hi
  have loc := inodeAddr_toNat hi
  have other := inodeAddr_toNat u.isLt
  refine viaPrefix u ?_ old high free
  unfold decInode
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp lo upper
  unfold prefixBytes Window at hp
  by_cases before : u.val ≤ i <;> omega

private theorem releasedType {v o : BitVec 32} (h : Released m s bp v o words n)
    (room : Room s 16) (old : vacant m) : vacant n := by
  cases h with
  | pipe off which hp ram =>
    rw [ram]
    have f := pipe_frame m hp (off := off) (by rcases which with h | h <;> omega)
    unfold pipeWrites at f
    exact offType f (.inl (by omega)) old
  | inode _ hi ram effect =>
    exact inodeType (m := m) hi room 0x202274 effect ram old

theorem putType {j : Fin 128} (h : PutEffect m s bp bx j words n)
    (room : Room s 40) (old : vacant m) : vacant n := by
  have step : vacant (decremented m j) := by
    have := fileField_toNat (i := j.val) (off := 0) (by omega)
    exact offType (dec_frame m j) (.inl (by omega)) old
  cases h with
  | shared _ _ ram => rw [ram]; exact step
  | last _ mid rel ram =>
    rw [ram]
    have push : vacant (pushed m s bp bx j) := by
      have := room.three (by decide)
      unfold Room at room
      exact offType (save3_frame (s := s) (n := 40) room (by decide) _ _ _ _) (.inr (by omega)) step
    have := fileField_toNat (i := j.val) (off := 4) (by omega)
    exact offType (untag_frame mid j) (.inl (by omega)) (releasedType rel room.after3 push)

theorem putBoth {j : Fin 128} (old : both m) (h : PutEffect m s bp bx j words n)
    (room : Room s 40) : both n :=
  ⟨putAccount old.1 h room,putType h room old.2⟩

theorem directoryType {x y : View} {v : Fin 16} {a : Addr} (ha : ExitStack a)
    (small : (cwd x.ram v).toNat < 256) (done : DirectoryDone x v a words y)
    (old : vacant x.ram) : vacant y.ram := by
  let t := memStore x.ram (fieldAddr v 724) 0#32
  have first : vacant t := by
    have := field_nat v (off := 724) (by decide)
    exact offType (store_frame x.ram (fieldAddr v 724) 0#32 (by omega)) (.inl (by omega)) old
  have addr : KernelObjects.Proc.inodeRefs (cwd x.ram v) = inodeRefs (cwd x.ram v).toNat :=
    inode_ea _
  have effect := done.effect
  have ram := done.ram
  unfold dropCwd at effect ram
  dsimp only at effect ram
  rw [addr] at effect ram
  have st : Room a 16 := by
    have prev := exit_room ha
    unfold Room at prev ⊢
    omega
  exact inodeType (m := t) small st 0x200fbd effect ram first

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
