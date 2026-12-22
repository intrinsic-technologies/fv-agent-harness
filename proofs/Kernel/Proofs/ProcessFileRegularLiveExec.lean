import Kernel.Proofs.ProcessFileRegularLiveFrame
import Kernel.Proofs.ProcessExecCommitRows
import Kernel.Proofs.ProcessFilesRelease

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe.Linked (store_frame)
open Direct.ProcessRun (fieldAddr field_nat)
open SlotModel.FaultDispatch (ExitStack)
open SlotModel.FsRecovery.Close (Room CellEffect Sweep ObjectArea Survivors backPc)
open SlotModel.ProcessRun (cwd dropCwd openRefs_addr exit_room drop_frame outsideDrop
  DirectoryDone Released closeRam close_frame)
open SlotModel.ProcessRun.Family (AtImageCall execSweepRoom execCallFrame)
open SlotModel.DwordCompare.Write (position)
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {a ret bp r14 bx : Addr} {x y z : View} {s i : Fin 16}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {j l : Nat} {execOnly : Bool}

private theorem surviveCell {f : Fin 32}
    (h : CellEffect m execOnly a bp i f FsRun.poolWords n) (st : Room a 48) :
    Survive m n := by
  cases h with
  | kept => exact Survive.of_frame (.refl _)
  | empty => exact Survive.clear m i f
  | put _ _ effect =>
    exact ((Survive.clear m i f).trans
      (Survive.saved (st.inode (by decide)) _ (backPc execOnly))).trans
        (Survive.put effect (Room.next (n := 40) st))

private theorem surviveSweep {k : Nat} (h : Sweep m execOnly a bp i FsRun.poolWords k n)
    (st : Room a 48) : Survive m n := by
  induction h with
  | zero => exact Survive.of_frame (.refl _)
  | step _ _ effect ih => exact ih.trans (surviveCell effect st)

theorem LiveTables.closeAll (old : LiveTables m)
    (h : SlotModel.FsRecovery.Close.Result m execOnly a bp r14 bx i FsRun.poolWords n)
    (st : Room a 72) : LiveTables n := by
  have first := Survive.off (SlotModel.FsRecovery.Close.save3_frame st (by decide) m bp r14 bx)
    (.inr (Nat.le_trans (by decide : 0x4292e0 ≤ 0x629300)
      (SlotModel.FsRecovery.Close.saved_three_high st)))
  exact old.transport (first.trans (surviveSweep h.sweep st.loop)) (h.survivors st)
    (fun k _ _ _ _ => .inl (fixedPosition st (h.frame st) k))

private theorem surviveDrop (st : Room a 80) (small : (cwd m i).toNat < 256) :
    Survive m (dropCwd m i a) := by
  have := field_nat i (off := 724) (by decide)
  have exactRef := openRefs_addr small
  unfold dropCwd
  dsimp only
  refine Survive.trans (n := memStore m (fieldAddr i 724) 0#32) ?_
    (Survive.trans ?_ (Survive.saved (st.inode (by decide)) _ 0x200fbd))
  · apply Survive.off (store_frame _ _ _ (by omega))
    left
    omega
  intro u hu _ off bits range
  have := inodeAddr_bounds small
  have := inodeAddr_bounds hu
  have field := fieldAddr_toNat hu (c := off) (by omega)
  symm
  exact load_store_apart _ _ (by omega)
    (apart_ino small hu exactRef field (by decide) (l := bits / 8) (by omega) (by omega))
    (by omega) (Nat.le_refl _)

theorem LiveTables.directory (old : LiveTables y.ram) (ha : ExitStack a)
    (small : (cwd y.ram i).toNat < 256) (done : DirectoryDone y i a FsRun.poolWords z) :
    LiveTables z.ram := by
  have room := exit_room ha
  have stack := (Room.next (n := 72) room).inode (by decide)
  have fields := (surviveDrop room small).trans (Survive.release done.effect small stack done.ram)
  have objects : Frame ObjectArea y.ram z.ram := by
    have := ha.lo
    have := ha.word
    have := stack.prev
    have := i.isLt
    refine Frame.trans ((drop_frame room small).mono ?_) ((done.effect.frame small stack).mono ?_)
    · intro q h
      unfold ObjectArea at h
      unfold outsideDrop Window
      omega
    intro q h
    unfold ObjectArea at h
    exact ⟨.inl (by omega),.inl (by omega)⟩
  apply old.transport fields (Survivors.of_frame objects)
  intro k _ _ _ _
  have base : (ofileAddr k.val).toNat = 0x211d60 + 24*k.val := FsRun.file_nat k.isLt
  have area : Inside ObjectArea (ofileAddr k.val) 24 :=
    ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩
  exact .inl (objects.load (n := 64) (area.sub 16 8 (by decide)))

theorem LiveTables.exit (old : LiveTables x.ram) (ha : ExitStack a)
    (done : Released x i a ret z) : LiveTables z.ram := by
  obtain ⟨y,hc,small,hd⟩ := done.trace
  have start : LiveTables (closeRam x a) := by
    refine LiveTables.framed ?_ old
    apply (close_frame ha x).mono
    intro p hp win
    have := ha.lo
    have := ha.word
    unfold FsRun.Records at hp
    unfold Window at win
    omega
  exact (start.closeAll hc.effect (Room.next (n := 72) (exit_room ha))).directory ha small hd

variable [Kernel.Proofs.NetworkConfig]

theorem LiveTables.releaseVisit (old : LiveTables b.cpu.external) (ha : ExitStack a)
    (visit : SlotModel.ReleaseVisit w e sig s i a ret j b l c) : LiveTables c.cpu.external := by
  obtain ⟨z,done,mt⟩ := visit.entry.release
  have start : LiveTables (view b).ram := old
  exact (start.exit ha done).frame (mt.mem.mono fun _ hp => ReadByte.input hp)

theorem LiveTables.imageCall (old : LiveTables d.cpu.external)
    (call : AtImageCall w e sig b i d l c) : LiveTables c.cpu.external := by
  obtain ⟨y,z,t,sw,out,img,mt⟩ := call.route
  have start : LiveTables y.ram := by
    rw [sw.ram]
    exact LiveTables.framed (execCallFrame _ _) old
  have launch : LiveTables t.ram := by
    rw [img.ram]
    exact LiveTables.framed (execCallFrame _ _) (start.closeAll out.effect execSweepRoom)
  exact launch.frame (mt.mem.mono fun _ hp => ReadByte.input hp)

theorem LiveTables.execTransfer : Exec.Transfer LiveTables := by
  constructor
  · intro m n fr _ old
    exact old.frame fr
  · intro w e sig b k i j a n l c _ call _ old
    exact old.imageCall call
  intro w e sig j a l c i _ visit old
  exact old.releaseVisit (a := 0x123fe70) ⟨by decide,by decide⟩ visit

theorem LiveTables.execUnmodified : AtResult LiveTables Exec.Unmodified := by
  intro w e sig b j i n ip t c _ _ stop old
  exact old.frame stop.1

theorem LiveTables.execCommit : AtResult LiveTables Exec.CommitStop := by
  intro w e sig b j i n ip t c _ _ stop old
  exact old.frame stop.2.2.2.2.2.1

end Kernel.Proofs.Direct.ProcessFiles.Regular
