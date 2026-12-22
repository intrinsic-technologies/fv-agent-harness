import Kernel.Proofs.ProcessOutExecInterfaces
import Kernel.Proofs.ProcessFilesClosePhysical
import Kernel.Proofs.FsSyscallRelease

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRecovery.Close (CellEffect Sweep Result Room saved_three_low backPc)
open SlotModel.ProcessRun (close_frame exit_room cwd drop_frame dropCwd outsideDrop exit_below)
open SlotModel.ProcessRun.Family (execCallFrame execSweepRoom ExecImageTick)
open SlotModel.FaultDispatch (ExitStack CleanupStep)
open ProcessFiles (Survive inodeInput poolOutside)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {execOnly : Bool} {s bp r14 bx : Addr} {i : Fin 16} {d : Fin 32}
  {words k : Nat} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b : PlatformState} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
private theorem cellSurvive (effect : CellEffect m execOnly s bp i d words n)
    (st : Room s 48) : Survive m n := by
  cases effect with
  | kept _ => exact Survive.of_frame (.refl _)
  | empty _ _ => exact Survive.clear _ _ _
  | put _ _ put =>
    exact ((Survive.clear m i d).trans
      (Survive.saved (st.inode (by decide)) _ (backPc execOnly))).trans
        (Survive.put put (Room.next (n := 40) st))

omit [Kernel.Proofs.NetworkConfig] in
private theorem sweepSurvive (h : Sweep m execOnly s bp i words k n) (st : Room s 48) :
    Survive m n := by
  induction h with
  | zero => exact Survive.of_frame (.refl _)
  | step _ _ effect ih => exact ih.trans (cellSurvive effect st)

omit [Kernel.Proofs.NetworkConfig] in
theorem resultSurvive (h : Result m execOnly s bp r14 bx i words n) (st : Room s 72) :
    Survive m n :=
  (Survive.of_frame ((saved_three_low st m bp r14 bx).mono fun _ hp => by
    unfold Window at hp
    omega)).trans (sweepSurvive h.sweep st.loop)

omit [Kernel.Proofs.NetworkConfig] in
private theorem callSurvive (m : Ram) (ret : Addr) :
    Survive m (memStore m 0x123fe98 ret) :=
  Survive.of_frame ((execCallFrame m ret).mono fun _ hp => by
    unfold Window at hp
    unfold FsRun.Records
    omega)

theorem imageFiles : ImageFiles := by
  intro w e sig b k i j a n l c hw call visit
  constructor
  · obtain ⟨y,z,t,pre,out,post,mt⟩ := call.route
    have first : Survive (view a).ram y.ram := by
      rw [pre.ram]
      exact callSurvive _ _
    have last : Survive z.ram t.ram := by
      rw [post.ram]
      exact callSurvive _ _
    exact ((first.trans (resultSurvive out.effect execSweepRoom)).trans last).trans
      (Survive.of_frame (mt.mem.mono fun _ hp => inodeInput hp))
  · exact visit.path.fold
      (fun _ z => Frame c6iMetalLayout.ramfsPool.contains a.cpu.external z.cpu.external)
      (.refl _) (fun _ _ _ _ prev _ step =>
        prev.trans ((SlotModel.ClockRow.checkedOutside (ExecImageTick.logged step).kernel).mono
          fun _ hp => poolOutside hw hp))

omit [Kernel.Proofs.NetworkConfig] in
private theorem surviveDrop (ha : ExitStack s) (small : (cwd m i).toNat < 256) :
    Survive m (dropCwd m i s) := by
  intro j hj _ c bits range
  symm
  apply (drop_frame (exit_room ha) small).load
  have := fieldAddr_toNat hj (c := c) (by omega)
  have := inodeAddr_toNat hj
  have := ha.lo
  have := exit_below ha
  have := i.isLt
  refine ⟨by omega,by omega,?_⟩
  intro p lo hi
  unfold outsideDrop Window
  refine ⟨by omega,?_,by omega⟩
  by_cases eq : (cwd m i).toNat = j <;> omega

private theorem trapPool (hw : valid w) (h : SlotModel.Trap.Checked w e sig k a b o) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external b.cpu.external := by
  apply h.outside.mono
  intro p hp
  have kept := poolOutside hw hp
  refine ⟨kept.1,?_⟩
  rintro (ws | ist)
  · exact kept.2 ws
  · have bound : 0x100000000 ≤ p.toNat ∧ p.toNat < 47 * 2^30 := hp
    unfold SlotModel.Trap.Ist at ist
    omega

theorem cleanupPool (hw : valid w) (h : CleanupStep w e sig k a b o) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external b.cpu.external := by
  rcases h with event | (step | sw)
  · cases event with
    | kernel p => exact (SlotModel.ClockRow.checkedOutside p).mono fun _ hp => poolOutside hw hp
    | trap p => exact trapPool hw p
    | write p => exact p.frame.mono fun _ hp => (poolOutside hw hp).1
  · exact trapPool hw step
  · exact sw.stable.mono fun _ hp => (poolOutside hw hp).1

theorem releaseFiles : ReleaseFiles := by
  intro w e sig s i ad ret j a l c hw ha h
  constructor
  · obtain ⟨z,rel,mt⟩ := h.entry.release
    obtain ⟨y,hc,small,hd⟩ := rel.trace
    have st := Room.next (n := 72) (exit_room ha)
    have first := Survive.of_frame ((close_frame ha (view a)).mono fun _ hp => by
      have := ha.lo
      have := exit_below ha
      unfold Window at hp ⊢
      omega)
    have swept := first.trans (resultSurvive hc.effect st)
    have dir := (surviveDrop ha small).trans
      (Survive.release hd.effect small (st.inode (by decide)) hd.ram)
    exact (swept.trans dir).trans (Survive.of_frame (mt.mem.mono fun _ hp => inodeInput hp))
  · exact h.steps.fold
      (fun _ z => Frame c6iMetalLayout.ramfsPool.contains a.cpu.external z.cpu.external)
      (.refl _) (fun _ _ _ _ prev _ step => prev.trans (cleanupPool hw step))

end Kernel.Proofs.Direct.ProcessOutside.Exec
