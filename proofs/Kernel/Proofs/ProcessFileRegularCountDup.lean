import Kernel.Proofs.ProcessFileRegularCountSweep
import Kernel.Proofs.ProcessFileRegularDup
import Kernel.Proofs.ProcessFileRegularClose

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Dup2
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

private theorem slotBoth {m : Ram} {i : Fin 16} {d : Addr} (old : both m)
    (small : d.toNat < 32) (a : BitVec 16) (b : BitVec 8) :
    both (SlotModel.FsRun.Fcntl.put m i d a b) := by
  refine ⟨slotAccount old.1 small a b,?_⟩
  intro u high free
  refine viaPrefix u ((put_outside (p := i) small m a b).mono ?_) old.2 high free
  intro p hit win
  have loc := SlotModel.FsRun.Fcntl.slot_nat i small
  have := inodeAddr_bounds u.isLt
  unfold prefixBytes Window at hit
  unfold Window at win
  omega

private theorem sourceBoth {x y : View} {i : Fin 16}
    (old : both x.ram) (caller : SlotModel.FsRun.Fcntl.Caller x i 0x200cae)
    (bal : FsRun.Balanced x.ram) (body : Body x y) (ok : ¬ Early x i) :
    both (SlotModel.FsRun.Fcntl.counted (frame (x.regs[4]-40) y)
      (SlotModel.FsRun.Fcntl.file y.ram i y.regs[6])) := by
  refine ⟨sourceAccount old.1 caller bal body ok,?_⟩
  have first : both (frame (x.regs[4]-40) y) := by
    obtain ⟨area,low⟩ := stackArea caller.stack
    have before : both y.ram := by rw [body.ram]; exact old
    refine stableBoth ((frame_frame area y).mono ?_) before
    intro p hp win
    have := (inside hp).2
    unfold Window at win
    omega
  have valid : SlotModel.FsRun.Fcntl.Valid (SlotModel.FsRun.Fcntl.file y.ram i y.regs[6]) := by
    rw [file_body body]
    exact (notEarly ok).2.2
  have addr := SlotModel.FsRun.Fcntl.ref_nat valid
  have hi := valid.2
  exact offType (counted_wf _ valid) (.inl (by omega)) first.2

theorem dupBoth [Kernel.Proofs.NetworkConfig] : AtResult both DupAt := by
  intro w e sig boot j i n ip t c _ _ ans old
  obtain ⟨_,_,_,src,_,h,x,y,rt,_,_,fresh,hd,mt,_,_,_,_,_,_,_,v,post,_,_,vm⟩ := ans
  have start : both (view h).ram := by
    refine replyBoth (i := i) ?_ old
    intro p hp
    exact (toDup2Entry fresh hd mt p hp).trans (src.frame p hp.1)
  have sp : (view h).regs[4] = 0x123ff18 := by
    rw [mt.regs,hd.keep 4 (by decide) (by decide),fresh.spAt]
  have caller : SlotModel.FsRun.Fcntl.Caller (view h) i 0x200cae :=
    (SlotModel.FsRun.Desc.dup2Caller fresh.toCaller
      (by rw [fresh.spAt]; unfold SlotModel.FsRun.Fcntl.Stack; decide) hd).actual mt
  refine readBoth (vm.mem.mono fun _ hp => FsRun.Records.input hp) ?_
  rcases post with ⟨_,back⟩ | ⟨z,b,e,_,_,_,_,_,ram⟩ |
    ⟨z,_,small,b,e,_,_,_,_,mid,put,ram⟩
  · rw [back.ram]
    exact start
  · rw [ram,emptyRam]
    exact slotBoth (sourceBoth start caller rt.balanced b e) (notEarly e).2.1 _ _
  have room : SlotModel.FsRecovery.Close.Room (((view h).regs[4]-40)-8) 40 := by
    rw [sp]
    unfold SlotModel.FsRecovery.Close.Room
    decide
  have st : FsRecovery.Inode.Stack ((view h).regs[4]-40) := by
    rw [sp]
    unfold FsRecovery.Inode.Stack
    decide
  have before : both (callRam (view h) z i) :=
    saveBoth (slotBoth (i := i) (sourceBoth start caller rt.balanced b e)
      small 0 0) st 0x202e90
  rw [ram]
  exact slotBoth (putBoth before put room) small _ _

theorem closeCalls [Kernel.Proofs.NetworkConfig] (answer : AfterAnswer both) :
    CallRow both (fun nr => nr = 5 ∨ nr = 28) := by
  intro w e sig boot j i n ip l ent call number cov next old
  rcases number with h | h
  · exact closeRow replyBoth answer closeBoth ent call h cov next old
  exact dupRow replyBoth answer dupBoth ent call h cov next old

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
