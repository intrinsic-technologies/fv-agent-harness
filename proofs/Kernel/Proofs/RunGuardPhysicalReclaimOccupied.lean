import Kernel.Proofs.ProcessParentOccupied
import Kernel.Proofs.ProcessDescriptorsAnswer
import Kernel.Proofs.ProcessDescriptorsSweep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick UserResources)
open Schedule (Logged)
open SlotModel (KernelChecked KernelState)
open SlotModel.Schedule (RoundEntry scanFirst prior_of_scan)
open SlotModel.SysTransition (CanResume)
open SlotModel.FaultDispatch (cleanupCost)
open SlotModel.FaultDispatch.OrphanScan
open SlotModel.ProcessRun (releaseCost exitStatus OrphanEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

open SlotModel.ProcessRun.Orphan (state frame_live)
open SlotModel.Kill (role_words)
open ProcessRun (RoleBytes)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z c u : PlatformState} {k l j t cost : Nat} {i : Fin 16} {ret : Addr} {o : StepObs}

abbrev WithOccupied (e : PlatformEnv) (sig : SignalSchedule) (P : Check) : Check :=
  fun k x y o => P k x y o ∧ ZombieBefore e sig k x y

omit [Kernel.Proofs.NetworkConfig] in
theorem ZombieBefore.ofRoles (fr : Frame RoleBytes x.cpu.external y.cpu.external) :
    ZombieBefore e sig k x y := by
  refine ⟨?_,ProcessParent.Safe.frame fr⟩
  intro v _ hit zero
  have final : state y.cpu.external v = 3 :=
    (Occupied.framedState hit v).trans (read_back _ _ _ (by decide) (by decide))
  exact (by decide : (3#32) ≠ 0) (final.symm.trans ((role_words fr v).1.trans zero))

omit [Kernel.Proofs.NetworkConfig] in
theorem orphanLive (live : Transport.live ProcessRun.lm x i)
    (fr : Frame RoleBytes x.cpu.external z.cpu.external) : Transport.live ProcessRun.lm z i :=
  (frame_live (c := z) fr i).mpr ((frame_live (c := x) (.refl _) i).mp live)

abbrev ReclaimOccupied (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) :=
  WithOccupied e sig (ReclaimEvent w e sig i)

theorem rejectScanOccupied {work : Nat} {code : BitVec 32}
    (sp : z.cpu.GPR[4] = 0x123ff00)
    (plan : Resume.PlanCost e sig (Occupied.SafeKernelTick w e sig) work t z
      (Occupied.KernelResult w e z i code)) :
    Resume.PlanCost e sig (Occupied.SafeKernelTick w e sig) work t z (fun n u =>
      Span e sig (Log.Step w e sig) t z n u ∧ t+work ≤ n ∧
      SlotModel.Ready w e u ∧ KernelState u ∧ SlotModel.Kept z u ∧ SlotModel.DataKept z u ∧
      u.cpu.RIP = 0x201077 ∧ u.cpu.GPR[4] = 0x123ff00 ∧
      Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i code) u.cpu.external) := by
  apply plan.history.weaken
  rintro n u ⟨log,lo,post,seg,keep,data,_,a,⟨pc,regs,same⟩,mt⟩
  have fr := mt.mem
  rw [same] at fr
  have eq : u.cpu.GPR = a.regs := mt.regs
  refine ⟨log.map (fun _ _ _ _ _ tick => tick.physical.logged),lo,post,seg,keep,data,mt.pc.trans pc,?_,fr⟩
  rw [eq]
  exact (regs 4 (by decide) (by simp)).trans sp

theorem RejectedOrphan.rescheduleOccupied (h : RejectedOrphan w e sig b i ret k x cost t z)
    (hb : Booted pin w e b) (live : Transport.live ProcessRun.lm x i)
    (ex : RejectedExit w e sig b i ret k x l y)
    (out : OrphanEntry w e i 0x123ff00 0x200dc1 y z) :
    Resume.PlanCost e sig (ReclaimOccupied w e sig i)
      (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5) + 11) t z
      (fun m d => RejectedPick w e sig b i ret k x
        (cost + (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5) + 11)) m d ∧
        SlotModel.DataKept x d ∧ UserState.System d.cpu ∧ d.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0 ∧
        ∃ n u, Span e sig (Log.Step w e sig) t z n u ∧
          t + (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5)) ≤ n ∧
          Span e sig (Logged e sig (KernelChecked w e sig)) n u m d ∧ n + 11 ≤ m ∧
          Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view y)))
            u.cpu.external ∧ Frame Inputs u.cpu.external d.cpu.external) := by
  have roles : Frame RoleBytes x.cpu.external y.cpu.external :=
    ex.exit.guards.mono fun _ hp => .inr hp
  have scan := rejectScanOccupied out.sp
    (Occupied.followKernelSafe (sig := sig) (k := t) (i := i) (code := exitStatus (view y))
      (SlotModel.kernelHandler hb.2.1) out.machine.ready h.kernel out.pc out.regs.proc
      out.regs.statusWord (orphanLive live (roles.trans out.roles)))
  refine (scan.map (Q := ReclaimOccupied w e sig i) fun _ _ _ _ _ hit =>
    ⟨.orphan hit.physical, hit.action.zombieBefore hit.parents⟩).history.bind (m := 11) ?_
  rintro n u ⟨leftPath,_,scanLog,lo,ready,kernel,keep,data,pc,sp,frame⟩
  have pop := rejectPopTrace (u := u) ex out pc sp frame
  apply ((rejectTailTrace (n := n) (sig := sig) hb ready kernel pop).map
    (Q := ReclaimOccupied w e sig i) fun _ _ _ _ _ hit =>
      ⟨.journal hit,.ofRoles (hit.frame.mono fun _ hp => .inl (.inl hp))⟩).history.weaken
  rintro m d ⟨rightPath,_,tailLog,len,post,seg,kept,data2,start,fr⟩
  refine ⟨?_,(ex.data.trans out.data).trans (data.trans data2),out.machine.system.transfer (keep.trans kept).regs,
    by rw [(data.trans data2).debugctl,out.machine.off],n,u,scanLog,lo,tailLog,len,frame,fr⟩
  have body := scanLog.map (Q := KernelChecked w e sig) (fun _ _ _ _ _ s => s.1.kernel)
  have tail := Logged.span tailLog
  have result := frame.trans fr
  have back := rejectRestoreRoot (d := d) out result
  have path := body.trans tail
  obtain ⟨cov,state,_⟩ := path.traced h.actual h.covered
  have status : exitStatus (view y) = 11 := by
    unfold exitStatus
    rw [ex.exit.status]
    rfl
  have elapsed := h.elapsed
  refine ⟨⟨cost,t,z,n,u,h,body,lo,tail,len,?_,fr,rfl⟩,
    h.checked.trans ((leftPath.trans rightPath).map fun _ _ _ _ edge hit => (hit.1.toTick (b := b) edge).checked),
    by omega,post,seg,prior_of_scan tail (by omega),
    kept.root.trans (keep.root.trans out.root),back,start,scanFirst.none back.cur,
    post.image out.machine.image (SlotModel.ProcessRun.Orphan.final_tables result),
    KernelChecked.memory path out.machine.ready post (keep.trans kept) out.machine.memory,
    ⟨l,y,ex,SlotModel.ProcessRun.Orphan.final_live out result⟩,h.registered.kernel hb path,cov,state⟩
  rw [status] at frame
  exact frame

theorem SweepScan.recoverOccupied (s : SweepScan w e sig b i ret k x y j c t z)
    (p : AnswerRestore w e sig b i ret k x) (res : UserResources w x)
    (exit : Span e sig (Logged e sig (KernelChecked w e sig)) k x l y)
    (ex : RejectedExit w e sig b i ret k x l y)
    (h : AnswerSweep w e sig i l y j c) :
    Resume.PlanCost e sig (ReclaimOccupied w e sig i)
      (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5) + 11) t z
      (fun m d => Reclaimed w e sig b i ret k x
        (150 + (releaseCost (view y) i 0x123ff00 + cleanupCost y.cpu.external i i) +
          (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5) + 11)) m d ∧
        ∃ n u, Span e sig (Log.Step w e sig) t z n u ∧
          t + (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5)) ≤ n ∧
          Span e sig (Logged e sig (KernelChecked w e sig)) n u m d ∧ n + 11 ≤ m ∧
          Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view y)))
            u.cpu.external ∧ Frame Inputs u.cpu.external d.cpu.external) := by
  apply (s.orphan.rescheduleOccupied p.boot (.inl p.owner.runnable) ex s.entry).weaken
  rintro m d ⟨pick,data,sys,off,n,u,scan,lo,tail,hi,mem,pop⟩
  have final := pick.afterResources p.boot res
  have device := p.afterDevice exit ex (s.service h) s.entry scan tail mem pop
  obtain ⟨cov,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨owner,channels⟩ := p.common.channels
  have old : Registry.ChannelState (traceWith e sig b) k owner :=
    ⟨p.seen,p.common.roles,channels⟩
  have after := s.files.trans ((AnswerChannels.orphan scan).trans (AnswerChannels.logged tail))
  have fresh := AnswerChannels.channels old atX cov (AnswerChannels.logged exit)
    h.journal h.kept after final.tables
  have clocks := ((((exit.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.1.1.priv.1).trans
    ((s.service h).map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.1.priv.1)).trans
    (scan.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.1.kernel.priv.1)).trans
    (tail.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.1.1.priv.1))
  have fixed := ProcessDescriptors.Fixed.answerSweep p.common.fixed p.seen atX cov
    (BlockFrame.Interior.span atX cov clocks (fun hit => hit))
    (AnswerChannels.logged exit) h.journal h.kept after final.tables
    (fun _ ne f => h.visit.others ⟨by decide,by decide⟩ ne f)
    (fun live => ((SlotModel.FaultDispatch.exitLive s.entry mem pop i).mp live).1 rfl)
  exact ⟨pick.reclaimed p data sys off final device fresh.roles ⟨owner,fresh.channels⟩ fixed,
    n,u,scan,lo,tail,hi,mem,pop⟩

theorem AnswerRestore.reclaimOccupied (p : AnswerRestore w e sig b i ret k x)
    (res : UserResources w x) (invalid : ¬ CanResume i x.cpu.external) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (ReclaimOccupied w e sig i) n k x
      (Reclaimed w e sig b i ret k x n) := by
  have bad := (p.invalidTrace res invalid).map (Q := ReclaimOccupied w e sig i)
    fun _ _ _ _ _ hit =>
      ⟨.journal hit,.ofRoles (hit.frame.mono fun _ hp => .inl (.inl hp))⟩
  suffices ∃ extra, Resume.PlanCost e sig (ReclaimOccupied w e sig i) (150 + extra) k x
      (Reclaimed w e sig b i ret k x (150 + extra)) by
    obtain ⟨extra,plan⟩ := this
    exact ⟨150+extra,by omega,plan⟩
  refine Cost.bindIndexed (S := fun extra => Reclaimed w e sig b i ret k x (150 + extra))
    bad.history ?_
  rintro l y ⟨before,_,exit,ex⟩
  have release := (AnswerSweep.releaseTrace p ex).map (Q := ReclaimOccupied w e sig i)
    fun _ _ _ _ _ hit =>
      ⟨.release (g := y) hit,.ofRoles (hit.control.1.1.1.2.2.mono fun _ hp => .inr (.inl (.inr hp)))⟩
  let work := releaseCost (view y) i 0x123ff00 + cleanupCost y.cpu.external i i
  have thenScan : Resume.PlanCost e sig (ReclaimOccupied w e sig i) work l y
      (fun t z => ∃ j c, AnswerSweep w e sig i l y j c ∧ SweepScan w e sig b i ret k x y j c t z) := by
    refine release.history.bind (m := cleanupCost y.cpu.external i i) ?_
    rintro j c ⟨middle,_,h⟩
    have span := (before.trans middle).map (Q := CheckedTick w e sig b) fun _ _ _ _ edge hit => (hit.1.toTick (b := b) edge).checked
    apply ((h.toScanTrace p.boot ex span).map (Q := ReclaimOccupied w e sig i)
      fun _ _ _ _ _ hit =>
        ⟨.unmap hit,.ofRoles ((hit.frame p.boot.1).mono fun _ hp => .inl (.inl hp))⟩).weaken
    exact fun scan => ⟨j,c,h,scan⟩
  suffices ∃ tail, Resume.PlanCost e sig (ReclaimOccupied w e sig i) (work + tail) l y
      (Reclaimed w e sig b i ret k x (150 + (work + tail))) by
    obtain ⟨tail,plan⟩ := this
    exact ⟨work + tail,plan⟩
  refine Cost.bindIndexed (S := fun tail => Reclaimed w e sig b i ret k x (150 + (work + tail)))
    thenScan ?_
  rintro t z ⟨j,c,h,s⟩
  refine ⟨2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5) + 11,
    (s.recoverOccupied p res exit ex h).weaken ?_⟩
  intro m d done
  rw [← Nat.add_assoc]
  exact done.1

end Kernel.Proofs.Direct.RunGuardCold
