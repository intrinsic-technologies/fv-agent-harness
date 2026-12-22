import Kernel.Proofs.ProcessFileRegularCountPut
import Kernel.Proofs.ProcessFileRegularCountClose

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRecovery.Close
open SlotModel.ProcessRun (closeRam close_frame exit_room)
open SlotModel.FaultDispatch (ExitStack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem clearBoth {m : Ram} (old : both m) (i : Fin 16) (d : Fin 32) :
    both (clear m i d) := by
  refine ⟨clearAccount old.1 i d,?_⟩
  intro u high free
  refine viaPrefix u ((clear_fixed m i d).mono ?_) old.2 high free
  intro p hit
  have loc := FsRecovery.descriptor_nat i d
  have := inodeAddr_bounds u.isLt
  unfold prefixBytes Window at hit
  unfold OffCell
  omega

theorem saveBoth {m : Ram} {s : Addr} (old : both m)
    (st : FsRecovery.Inode.Stack s) (dest : Addr) :
    both (FsRecovery.Inode.saved m s dest) :=
  ⟨saveAccount old.1 st dest,saveType st dest old.2⟩

private theorem cellBoth {m n : Ram} {execOnly : Bool} {s bp : Addr}
    {i : Fin 16} {d : Fin 32} {words : Nat} (old : both m) (st : Room s 48)
    (h : CellEffect m execOnly s bp i d words n) : both n := by
  cases h with
  | kept => exact old
  | empty => exact clearBoth old i d
  | put _ _ effect =>
    exact putBoth (saveBoth (clearBoth old i d) (st.inode (by decide)) (backPc execOnly))
      effect (Room.next (n := 40) st)

theorem sweepBoth {m n : Ram} {execOnly : Bool} {s bp : Addr}
    {i : Fin 16} {words k : Nat} (old : both m) (st : Room s 48)
    (h : Sweep m execOnly s bp i words k n) : both n := by
  induction h with
  | zero => exact old
  | step _ _ effect ih => exact cellBoth ih st effect

theorem closeAllBoth {m n : Ram} {execOnly : Bool} {s bp r14 bx : Addr}
    {i : Fin 16} {words : Nat} (old : both m) (st : Room s 72)
    (h : SlotModel.FsRecovery.Close.Result m execOnly s bp r14 bx i words n) : both n := by
  have first := stableBoth ((saved_three_low st m bp r14 bx).mono
    (fun _ hp => (inside hp).2)) old
  exact sweepBoth first st.loop h.sweep

theorem exitBoth {x z : View} {i : Fin 16} {a ret : Addr} (old : both x.ram)
    (live : active x.ram i) (ha : ExitStack a)
    (done : SlotModel.ProcessRun.Released x i a ret z) : both z.ram := by
  refine ⟨exitAccount old.1 live ha done,?_⟩
  obtain ⟨y,hc,small,hd⟩ := done.trace
  have start : both (closeRam x a) := by
    refine readBoth ((close_frame ha x).mono ?_) old
    intro p hp win
    have := ha.lo
    have := ha.word
    unfold FsRun.Records at hp
    unfold Window at win
    omega
  have room := Room.next (n := 72) (exit_room ha)
  exact directoryType ha small hd (closeAllBoth start room hc.effect).2

theorem closeBoth [Kernel.Proofs.NetworkConfig] : AtResult both CloseAt := by
  intro w e sig boot j i n ip t c _ _ ans old
  obtain ⟨_,_,_,src,_,_,x,y,_,_,fresh,hd,_,_,_,_,_,_,_,_,v,ex,_,vm⟩ := ans
  have start : both x.ram := by
    refine replyBoth (i := i) ?_ old
    intro p hp
    rw [hd.mem]
    exact (fresh.afterPush.frame p hp.2).trans (src.frame p hp.1)
  refine readBoth (vm.mem.mono fun _ hp => FsRun.Records.input hp) ?_
  have room := SlotModel.FsRecovery.SysClose.room
  have effect := ex.effect
  split at effect
  · refine putBoth ?_ effect.put (SlotModel.FsRecovery.SysClose.nested room)
    exact stableBoth ((SlotModel.FsRecovery.SysClose.pair_low room _ _).mono
      fun _ hp => (inside hp).2) (clearBoth start _ _)
  rw [effect]
  exact start

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
