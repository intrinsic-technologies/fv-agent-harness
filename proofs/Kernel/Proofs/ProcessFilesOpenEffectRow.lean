import Kernel.Proofs.VisitDescriptorPipe2PhysicalAnswer
import Kernel.Proofs.PrepMapSeekStore
import Kernel.Proofs.KeyHandoffFirst
import Kernel.Proofs.ProcessFileRegularDispatch
import Kernel.Proofs.ProcessFilesOpenResult
import Kernel.Proofs.ProcessFilesOpenEffectResult
import Kernel.Proofs.ProcessFilesChmodSource

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.DescriptorPhysical
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Commons)
open Assembly.Slice (CheckedTick LaterUser PeerState)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry ScheduledAnswer AnswerAt
  AnswerWords GuardBytes)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
open Kernel.Proofs.Direct.NetRun.DenialVisit (LeafCert Widen)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j n cost l : Nat} {i : Fin 16} {ip : Addr}

theorem openAnswerFrame (he : EnvValid c6iMetalLayout e)
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : RepliedW w e sig b j i ip l c) (long : j+1+cost ≤ l)
    (value : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock) :
    Resume.PlanCost e sig (Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf SlotModel.FsRun.FamilyFiles.VisitStatPath.HistKeptF w e sig) 14 l c (fun l' d =>
      WidePick w e sig b j n i ip (view c).regs[0] cost l' d ∧ Assembly.Slice.UserResources w d ∧
      Frame (SlotModel.SysSeek.preserved i) c.cpu.external d.cpu.external) := by
  obtain ⟨k,a,pre,ent,body,desc,keep,kp,dk,mx,words⟩ := rp.route
  have hw := ent.selected.ready.world
  have o := ent.origin
  apply (VisitStatPath.replyLeafPlanF (l := l) he rp.reply rp.top rp.state value rp.ready rp.kernel).weaken
  rintro l' d ⟨⟨reply,lo,rd,kc,kp',dk',t,atS,tram,mt⟩,_⟩
  have steps : Span e sig (SlotModel.KernelChecked w e sig) l c l' d :=
    reply.map fun _ _ _ _ _ s => s.1.kernel
  have frT : Frame (FreshKeepW i) (view c).ram t.ram := by
    rw [tram]
    have ra := SlotModel.SysTransition.rax_nat i
    have tf := procTF_nat i
    have hi := i.isLt
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro q hq lo hi'
    have out := hq.1.2.1.1
    unfold OutsideTF Window at out
    rw [tf] at out
    omega
  have keepAD : Frame (FreshKeepW i) a.cpu.external d.cpu.external :=
    keep.trans (frT.trans (mt.mem.mono fun _ hp => hp.1.1))
  have keepJ : Frame (FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1.1).trans keepAD
  have guardsJ : Frame GuardBytes (traceWith e sig b j).cpu.external d.cpu.external :=
    FreshKeepW.guards keepJ
  have kAD : SlotModel.Kept a d := kp.trans kp'
  have dAD : SlotModel.DataKept a d := dk.trans dk'
  have wordsT : AnswerWords i (view a) (view c).regs[0] t.ram := by
    rw [tram]
    exact SlotModel.SysTransition.answer_write words _
  have ans : AnswerAt (traceWith e sig b) j i (view (traceWith e sig b (j+1)))
      (view c).regs[0] (view d) := by
    refine ⟨⟨mt.pc.trans atS.pc,by rw [mt.regs,atS.sp],by rw [mt.regs,atS.tf],
      (mt.mem.load (by direct_bounds)).trans atS.ret⟩,?_,guardsJ⟩
    intro q hq
    have word := (wordsT.transfer mt.mem) q hq
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from ent.regs] at word
    exact word
  have sel := ent.selected
  have seld : SlotModel.Selected w e i d :=
    ⟨rd,kc,sel.system.transfer kAD.regs,rd.image sel.image (FreshKeepW.tables keepAD),
      kAD.root.trans sel.root,SlotModel.KernelChecked.memory steps rp.ready rd kp' rp.memory,
      by rw [dAD.debugctl]; exact sel.off⟩
  have sa : ScheduledAnswer w e (traceWith e sig b) j i (view c).regs[0] d :=
    ⟨seld,dAD.ordinary ent.data,ans⟩
  have stateAD (v : Fin 16) : SlotModel.Schedule.stateWord d.cpu.external v =
      SlotModel.Schedule.stateWord a.cpu.external v :=
    (FreshKeepW.word keepAD v (off := 688) (k := 4) (by decide) (by decide)).load
      ⟨(ProcessRun.field_workspace v (off := 688) (n := 4) (by decide)).1,
        (ProcessRun.field_workspace v (off := 688) (n := 4) (by decide)).2.1,fun _ lo hi => ⟨lo,hi⟩⟩
  have stateJA : SlotModel.Schedule.stateWord a.cpu.external i =
      SlotModel.Schedule.stateWord (traceWith e sig b j).cpu.external i :=
    ent.frame.load ((ProcessRun.field_workspace i (off := 688) (n := 4) (by decide)).mono
      fun _ hp => (Or.inl hp : Inputs _))
  have runJ : SlotModel.Schedule.stateWord (traceWith e sig b j).cpu.external i = 1 :=
    (ProcessRun.field_load (traceWith e sig b j) i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec o.runnable)
  have runD : ProcessRun.field d i ProcessRun.lm.procStateOff = 1 :=
    UInt32.toBitVec_inj.mp ((ProcessRun.field_load d i (off := 688) (by decide)).symm.trans
      (((stateAD i).trans stateJA).trans runJ))
  have rtd : FsRun.RuntimeTables w d.cpu.external := by
    have rT : FsRun.RuntimeTables w t.ram := by
      rw [tram]
      exact SlotModel.FsRecovery.SysClose.returned_tables rp.tables i _
    exact rT.frame (mt.mem.mono fun _ hp => FsRun.Records.input hp)
  have filesCD : Frame Registry.fileBytes c.cpu.external d.cpu.external :=
    reply.fold (fun _ z => Frame Registry.fileBytes c.cpu.external z.cpu.external) (.refl _)
      fun _ _ _ _ prev _ s => prev.trans (s.1.frame.mono kept_files)
  have path : Span e sig (WideTick w e sig b) k a l' d :=
    body.trans (reply.map fun _ _ _ _ _ s => .inl (.inr (.inl s)))
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨rolesK,_⟩ := call.pidRegistry pre ch
  have roles := SlotModel.FaultDispatch.RolesCut.span_roles path ent.state ent.covered
    (fun hit _ => ⟨(hit.lite hw).2.1,(hit.lite hw).2.2.1⟩) rolesK
  have leK := SlotModel.FaultDispatch.RolesCut.span_le pre
  have leL := SlotModel.FaultDispatch.RolesCut.span_le body
  obtain ⟨covL,atL,_⟩ := body.traced ent.state ent.covered
  have stateCD (v : Fin 16) : SlotModel.Schedule.stateWord d.cpu.external v =
      SlotModel.Schedule.stateWord c.cpu.external v :=
    (FreshKeepW.word (frT.trans (mt.mem.mono fun _ hp => hp.1.1)) v (off := 688) (k := 4)
      (by decide) (by decide)).load
      ⟨(ProcessRun.field_workspace v (off := 688) (n := 4) (by decide)).1,
        (ProcessRun.field_workspace v (off := 688) (n := 4) (by decide)).2.1,fun _ lo hi => ⟨lo,hi⟩⟩
  obtain ⟨ownerL,chL⟩ := rp.channels
  have channels := FsRun.Channels.of_span chL ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩
    atL covL (reply.map (Q := Tick w e sig b) fun _ _ _ _ _ s => .inr (.inl s))
    (fun _ _ _ _ hit => (hit.park hw).2.2.2.2.2) (FsRun.SameChannels.of_files filesCD)
    (fun v live => RunGuardCold.parkLive (nr := 0) (.inl (stateCD v)) live) roles
  have fixL := ProcessDescriptors.Fixed.of_spanC rp.fixed ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩
    atL covL (reply.map (Q := Tick w e sig b) fun _ _ _ _ _ s => .inr (.inl s))
    (fun _ _ _ _ hit => ⟨(hit.park hw).2.2.2.2.2,(hit.park hw).1.1.kernel⟩)
    (FsRun.SameChannels.of_files filesCD)
    (fun v live => RunGuardCold.parkLive (nr := 0) (.inl (stateCD v)) live) roles
  have mxD : d.cpu.MXCSR = c.cpu.MXCSR :=
    reply.fold (fun _ z => z.cpu.MXCSR = c.cpu.MXCSR) rfl fun _ _ _ _ prev _ s => s.1.mxcsr.trans prev
  have descD : UserRun.TableFrame a d := desc.trans (UserRun.TableFrame.block steps)
  have cond : UserRun.Conditions w sig l' d := by
    refine ⟨⟨rd.present,rd.precise⟩,⟨?_,?_,?_⟩,rp.prior.block steps,descD.gdt ent.conditions.gdt⟩
    · rw [kc.ss]; rfl
    · rw [kc.ss]; rfl
    · rw [mxD]; exact mx ent.conditions.mxcsr
  obtain ⟨ioD,dmaD⟩ := SlotModel.Schedule.resourceKernel hw rp.io rp.dma steps
  have ures : Assembly.Slice.UserResources w d :=
    src.resources.keep rtd ⟨ioD,dmaD⟩ (keepJ.mono fun _ hp => resource_keepW hp)
  refine ⟨⟨p,src,chk,call,⟨⟨k,a,pre,ent,path,descD⟩,by omega,sa,runD,
    (SlotModel.SysTransition.same_current guardsJ).trans o.current,⟨ownerL,channels⟩,rtd,cond,?_,
    FreshKeepW.peers keepJ src.peers,fixL⟩⟩,ures,?_⟩
  · intro q hq
    exact ((FreshKeepW.driver keepJ) q hq).trans (call.call.frame q hq.input).symm
  · intro q hq
    have mem := mt.mem q hq.1
    rw [tram] at mem
    exact mem.trans ((SlotModel.SysSeek.storeFrame i (view c).ram _) q hq.2)

end Kernel.Proofs.Direct.RunGuardCold.Fresh.DescriptorPhysical

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open RunGuardCold.Fresh (RepliedW)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem wide {P : Ram → Prop} (frame : ReplyFrame P) (schedule : AfterAnswer P)
    {w e sig b j i n ip l t} (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (cov : CoveredPrefix e sig b l)
    (next : NextUser (traceWith e sig b) j l) (le : t ≤ l)
    (rp : RepliedW w e sig b j i ip t (traceWith e sig b t))
    (nb : (view (traceWith e sig b t)).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (long : j+1+1 ≤ t) (old : P (traceWith e sig b t).cpu.external) :
    P (traceWith e sig b l).cpu.external := by
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have plan := RunGuardCold.Fresh.DescriptorPhysical.openAnswerFrame (cost := 1)
    call.env ent.here ent.src chk call rp long nb
  obtain ⟨m,d,_,bound,_,elapsed,pick,res,fr⟩ :=
    KeyHandoff.before_user plan.history.toPrefix rfl (cov.mono le)
      (fun h => h.1.1.kernel.priv.1) le next.user
  exact schedule ent (pick.ready (by decide) res) cov next (by omega) bound (frame fr old)

theorem openRow {P : Ram → Prop} (plan : ProcessPath.Plan)
    (denied : DenialRow P) (frame : ReplyFrame P) (schedule : AfterAnswer P)
    (step : AtResult P OpenResult.AtReturn) : CallRow P (fun nr => nr = 4) := by
  intro w e sig b j i n ip l ent call nr cov next old
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact denied ent call (by rw [nr]; unfold CheckedNumber; decide) cap cov next old
  obtain ⟨t,le,app,rp,nb,long,_⟩ := openResult ent call nr cap next.order (.inl next.user)
  obtain ⟨u,_,seen,stop⟩ :=
    OpenResult.result plan arrivedSource ent call nr cap next.order (.inl next.user)
  have eq := unique seen app
  subst u
  exact wide frame schedule ent call cov next le rp nb long (step ent call stop old)

end Kernel.Proofs.Direct.ProcessFiles.Regular
