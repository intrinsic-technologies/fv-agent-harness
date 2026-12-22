import Kernel.Proofs.ProcessExecCommitReply
import Kernel.Proofs.ProcessRunForkErrors

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
open SlotModel.SysTransition (Reply AtSchedule)
open SlotModel.SysSeek (ReadByte)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f u z : PlatformState} {k j n l t s : Nat} {ip : Addr}
  {P : Ram → Prop} {m r : Ram}

theorem raxReads (ram : ExecRaxRam i m r) : Frame ReadByte m r := by
  rintro p (table | row)
  · exact ram.frame p (.inl (.inr (.inr (.inr (.inl table)))))
  · have := Direct.RoleLoader.proc_nat i
    have := i.isLt
    exact (ram p (ReadByte.input (.inr row))).trans
      (execRaxFrame i m p (by unfold Window; omega))

variable [Kernel.Proofs.NetworkConfig]

theorem freshTail (v : ExecRestoring w e sig b i j a d.cpu.external l f)
    (vec : ExecVectors w e sig b i j a n t d) (cut : CommitInput w e sig b k i ip j a)
    (words : ExecReplyWords i a.cpu.external) (rep : Reply i (view f))
    (zero : (view f).regs[0] = 0) : CommitReturned w e sig b i l f := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have hb := here.boot
  have outer := (v.words vec words).1.outer
  have cert := PhysicalJournal.Checked.SlotModel.SysTransition.Reply.nonblocking rep outer
    (v.runnableFrom vec cut) (by rw [zero]; decide)
  rw [zero] at cert
  have plan := v.toExecKernelVisit.finishLeafPlanS hb cert fun post mt => by
    have mem := execRaxActual post.2 mt
    exact ⟨mem.frame.mono (fun _ => .inl),mem.breaks⟩
  refine ⟨v.selected.ready.core.priv,rep.pc,zero,?_⟩
  apply plan.history.toPrefix.weaken
  rintro q y ⟨path,time,next,x,⟨sch,eq⟩,mt⟩
  have mem := execRaxActual eq mt
  have state : ExecRestoring w e sig b i j a d.cpu.external q y :=
    ⟨next,mem.context v.context,mem.unowned v.unowned,v.frame.trans mem.frame⟩
  have atSchedule := actualSchedule sch mt
  have low := path.map (Q := SlotModel.KernelChecked w e sig) fun _ _ _ _ _ s => s.1.1.kernel
  have tables : Frame BootPT.area f.cpu.external y.cpu.external :=
    mem.frame.mono fun _ hp => .inl (.inr (.inr (.inr (.inr hp))))
  exact ⟨by omega,atSchedule,raxReads mem,.inl ⟨(state.freshFrom vec cut atSchedule).toExecFreshReady,
    SlotModel.ProcessRun.fork_low_reads hb.2.1 hb.1 low tables i⟩⟩

theorem imageRoute (move : Transfer P)
    (v : ExecCommitted w e sig b i j a d.cpu.external l f)
    (vec : ExecVectors w e sig b i j a n t d) (cut : CommitInput w e sig b k i ip j a)
    (words : ExecReplyWords i a.cpu.external) : Route P w e sig b i l f := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have plan := Kernel.Proofs.ExecCommitReply.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecKernelVisit.finishLeafPlanS
    v.toExecRestoring.toExecKernelVisit here.boot (imageZero v vec words) fun post mt => by
      have fr := (ZeroAt.actual post mt).2.2
      exact ⟨fr.mono (fun _ hp => hp.input),fun _ => .inl (fr.mono fun _ hp => execBreakInput hp)⟩
  refine routeOfCost (CopyGuard.Caller.PlanCost.history plan) (fun _ st => st.1.1.kernel.priv.1) ?_
  rintro q y ⟨path,_,next,x,result,mt⟩
  obtain ⟨rep,zero,fr⟩ := ZeroAt.actual result mt
  have state : ExecRestoring w e sig b i j a d.cpu.external q y :=
    ⟨next,v.context.frame (fr.mono fun _ hp => execContextInput hp),
      (fr.load (a := 0x20d1f8) (n := 32) (by direct_bounds)).trans v.unowned,
      v.frame.trans (fr.mono fun _ hp => hp.input)⟩
  exact ⟨move.frame (fr.mono fun _ hp => ReadByte.input hp) (leavesPool here.boot.1 path),
    freshTail state vec cut words rep zero⟩

theorem exitRoute (move : Transfer P)
    (v : ExecFailed w e sig b i j a l f) (cut : CommitInput w e sig b k i ip j a)
    (words : ExecReplyWords i a.cpu.external)
    (h : ExecOrphan w e sig i l f t z) (scan : ExecScanned w e sig i f t z s u)
    (cleanup : Span e sig (ExecCleanupTick w e sig b f i) l f t z) :
    Route P w e sig b i s u := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have inp := Direct.NetRun.DenialVisit.Widen.input (fun _ hp => Journal.kept_input hp)
  have handler : SlotModel.KernelHandler w e sig := SlotModel.kernelHandler here.boot.2.1
  have plan := Ordinary.follow (i := s) inp handler scan.ready scan.kernel
    (exitZero scan h (words.keep v.reply)) (.refl _)
  refine routeOfCost (CopyGuard.Caller.PlanCost.history plan) (fun _ st => st.1.1.kernel.priv.1) ?_
  rintro q y ⟨path,time,ready,seg,keep,data,_,x,result,mt⟩
  obtain ⟨rep,zero,fr⟩ := ZeroAt.actual result mt
  refine ⟨move.frame (fr.mono fun _ hp => ReadByte.input hp) (leavesPool here.boot.1 path),
    ready.core.priv,rep.pc,zero,?_⟩
  have stk := SlotModel.ProcessRun.Orphan.final_outer execExitStack scan.mem h.entry.stack
  have outer : memLoad u.cpu.external 0x123ff48 64 = 0x2070b2 := by
    refine (stk.load ?_).trans (words.keep v.reply).outer
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    unfold Window
    simp only [BitVec.reduceToNat] at lo hi ⊢
    omega
  have code := ExecJournal.Checked.SlotModel.ProcessExit.exit_dispatch_tail result.1
    (by rw [result.2.2]; exact scan.dead h) (by rw [result.2.2]; exact outer)
  have last := Avoid.followOther (i := q) inp handler ready seg code mt
  apply last.history.toPrefix.weaken
  rintro r c ⟨suffix,len,rd,kernel,kc,dc,_,back,⟨sch,ram⟩,actual⟩
  have frame := actual.mem
  rw [ram,result.2.2] at frame
  have receipt := actualSchedule sch actual
  have leaves := path.trans suffix
  have returned : ExecReturned w e sig i f t z r c :=
    ⟨⟨s,u,scan,leaves,by omega,frame⟩,(scan.kept.trans keep).trans kc,
      (scan.data.trans data).trans dc,rd,kernel,receipt⟩
  have span : Span e sig (ExecExitTick w e sig b f i) l f r c :=
    ((cleanup.map (Q := ExecExitTick w e sig b f i) fun _ _ _ _ _ step => .inl step).trans
      (scan.path.map fun _ _ _ _ _ step => .inr (.inl step))).trans
      (leaves.map fun _ _ _ _ _ step => .inr (.inr step))
  have final : Frame Inputs y.cpu.external c.cpu.external :=
    fun p hp => (frame p hp).trans (fr p hp).symm
  have stopped := returned.exitedFrom v h cut span
  exact ⟨by omega,receipt,final.mono (fun _ hp => ReadByte.input hp),.inr stopped⟩

end Kernel.Proofs.Direct.ProcessFiles.Exec
