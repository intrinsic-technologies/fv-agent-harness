import Kernel.Proofs.ProcessOutsideRescanFrames
import Kernel.Proofs.ProcessOutsideRejectSweep
import Kernel.Proofs.RunGuardPhysicalReclaimOccupied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Reject
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open Assembly.Slice (CheckedTick UserResources)
open Schedule (Logged)
open SlotModel (KernelChecked KernelState)
open SlotModel.Schedule (RoundEntry scanFirst prior_of_scan)
open SlotModel.SysTransition (Reschedule)
open SlotModel.FaultDispatch (cleanupCost)
open SlotModel.FaultDispatch.OrphanScan
open SlotModel.ProcessRun (releaseCost exitStatus OrphanEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

open SlotModel.ProcessRun.Orphan (state frame_live)
open SlotModel.Kill (role_words)
open ProcessRun (RoleBytes)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z c u : PlatformState} {k l j t cost : Nat} {i : Fin 16} {ret : Addr} {o : StepObs}

theorem ordinaryTail {n : Nat} (hb : Booted pin w e b)
    (ready : SlotModel.Ready w e u) (kernel : KernelState u)
    (cert : Return.Cert 11 (view u) (fun v => Reschedule v ∧ v.ram = u.cpu.external)) :
    Resume.PlanCost e sig (ScanLog.KernelTick Return.kept w e sig) 11 n u (fun m d =>
      Span e sig (Logged e sig (KernelChecked w e sig)) n u m d ∧ n+11 ≤ m ∧
      SlotModel.Ready w e d ∧ KernelState d ∧ SlotModel.Kept u d ∧ SlotModel.DataKept u d ∧
      RoundEntry 0x2071d0 (view d) ∧ Frame Inputs u.cpu.external d.cpu.external) := by
  have plan := ScanLog.followKernel (k := n) (sig := sig)
    (SlotModel.kernelHandler hb.2.1) ready kernel
    input (Return.filtered cert) (.refl _)
  apply plan.history.weaken
  rintro m d ⟨last,len,post,seg,keep,data,_,v,⟨r,same⟩,md⟩
  have fr := md.mem
  rw [same] at fr
  exact ⟨last.map (fun _ _ _ _ _ step => Logged.ordinary (ReturnLog.journal (P := Return.Extra) step)),len,post,seg,keep,data,
    ⟨md.pc.trans r.pc,by rw [md.regs,r.sp],by rw [md.regs,r.tf],
      (md.mem.load (by direct_bounds)).trans r.ret⟩,fr⟩

abbrev ScanCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) : Check := fun r a d obs =>
  ReclaimTick w e sig b i r a d obs ∧ Frame PositionBytes a.cpu.external d.cpu.external ∧
    d.cpu.CPL = 0

theorem reschedule (h : RejectedOrphan w e sig b i ret k x cost t z)
    (hb : Booted pin w e b) (live : Transport.live ProcessRun.lm x i)
    (ex : RejectedExit w e sig b i ret k x l y)
    (out : OrphanEntry w e i 0x123ff00 0x200dc1 y z) :
    Resume.PlanCost e sig (ScanCheck w e sig b i)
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
  refine (scan.map (Q := ScanCheck w e sig b i) fun _ _ _ _ _ hit =>
    ⟨.orphan hit.physical.logged,
      fun p hp => Or.elim hp (actionRead hit.action.physical p) (kernelPool hb.1 hit.detail.kernel p),
      hit.detail.kernel.priv.2⟩).history.bind (m := 11) ?_
  rintro n u ⟨leftPath,_,scanLog,lo,ready,kernel,keep,data,pc,sp,frame⟩
  have certPop := pop (u := u) ex.exit out pc sp frame
  apply ((ordinaryTail (n := n) (sig := sig) hb ready kernel certPop).map
    (Q := ScanCheck w e sig b i) fun _ _ _ _ _ hit =>
      ⟨.journal (ReturnLog.journal (P := Return.Extra) hit),kernelPositions hb.1 hit,
        hit.kernel.priv.2⟩).history.weaken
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
    h.checked.trans ((leftPath.trans rightPath).map fun _ _ _ _ _ hit => hit.1.checked),
    by omega,post,seg,prior_of_scan tail (by omega),
    kept.root.trans (keep.root.trans out.root),back,start,scanFirst.none back.cur,
    post.image out.machine.image (SlotModel.ProcessRun.Orphan.final_tables result),
    KernelChecked.memory path out.machine.ready post (keep.trans kept) out.machine.memory,
    ⟨l,y,ex,SlotModel.ProcessRun.Orphan.final_live out result⟩,h.registered.kernel hb path,cov,state⟩
  rw [status] at frame
  exact frame

theorem recover (s : SweepScan w e sig b i ret k x y j c t z)
    (p : AnswerRestore w e sig b i ret k x) (res : UserResources w x)
    (exit : Span e sig (Logged e sig (KernelChecked w e sig)) k x l y)
    (ex : RejectedExit w e sig b i ret k x l y)
    (h : AnswerSweep w e sig i l y j c) :
    Resume.PlanCost e sig (ScanCheck w e sig b i)
      (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5) + 11) t z
      (fun m d => Reclaimed w e sig b i ret k x
        (150 + (releaseCost (view y) i 0x123ff00 + cleanupCost y.cpu.external i i) +
          (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5) + 11)) m d ∧
        ∃ n u, Span e sig (Log.Step w e sig) t z n u ∧
          t + (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5)) ≤ n ∧
          Span e sig (Logged e sig (KernelChecked w e sig)) n u m d ∧ n + 11 ≤ m ∧
          Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view y)))
            u.cpu.external ∧ Frame Inputs u.cpu.external d.cpu.external) := by
  apply (reschedule s.orphan p.boot (.inl p.owner.runnable) ex s.entry).weaken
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

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Reject
