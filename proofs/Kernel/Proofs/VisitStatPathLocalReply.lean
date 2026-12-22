import Kernel.Proofs.VisitStatPathReply
import Kernel.Proofs.VisitStatPathFilter
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitStatPath
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Commons)
open Assembly.Slice (CheckedTick LaterUser PeerState)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry ScheduledAnswer AnswerAt
  AnswerWords GuardBytes)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

open SlotModel.FsRun.FamilyFiles.VisitStatPath (HistKeptF FilterBytes fileLeafF leafHistoryF)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {j n cost l l' : Nat} {i : Fin 16} {ip : Addr} {t : View}

theorem replyLeafPlanF (he : EnvValid c6iMetalLayout e)
    (rep : SlotModel.SysTransition.Reply i (view c))
    (top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2)
    (ready : memLoad (view c).ram (SlotModel.SysTransition.stateCell i) 32 = 1)
    (value : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (rd : SlotModel.Ready w e c) (kc : SlotModel.KernelState c) :
    Resume.PlanCost e sig (NetRun.DenialVisit.Leaf HistKeptF w e sig) 14 l c (fun l' d =>
      (Span e sig (Registry.PC.Avoid.Step HistKept w e sig) l c l' d ∧ l + 14 ≤ l' ∧
      SlotModel.Ready w e d ∧ SlotModel.KernelState d ∧ SlotModel.Kept c d ∧
      SlotModel.DataKept c d ∧ ∃ t, SlotModel.SysTransition.AtSchedule t ∧
        t.ram = memStore (view c).ram (SlotModel.SysTransition.raxCell i) (view c).regs[0] ∧
        Matches t (view d)) ∧ Frame FilterBytes c.cpu.external d.cpu.external) := by
  apply (Registry.PC.Avoid.followOther (i := l) (sig := sig)
    (NetRun.DenialVisit.Widen.input SlotModel.FsRun.FamilyFiles.VisitStatPath.HistKeptF.input)
    (SlotModel.kernelHandler he) rd kc
    (fileLeafF (SlotModel.ProcessKill.Framed.Safe.Reply.nonblocking rep top ready value))
    (.refl _)).history.weaken
  rintro l' d ⟨span,lo,rd',kc',kp,dk,_,t,⟨atS,tram⟩,mt⟩
  exact ⟨⟨span.map fun _ _ _ _ _ s => leafHistoryF s,lo,rd',kc',kp,dk,t,atS,tram,mt⟩,
    SlotModel.FsRun.FamilyFiles.VisitStatPath.Span.filter
      (fun hit => SlotModel.FsRun.FamilyFiles.VisitStatPath.Leaf.filter (fun _ h => .inr h) hit) span⟩

theorem answerPost (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : Replied w e sig b j i ip l c) (long : j+1+cost ≤ l)
    (reply : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) l c l' d) (lo : l + 14 ≤ l')
    (rd : SlotModel.Ready w e d) (kc : SlotModel.KernelState d) (kp' : SlotModel.Kept c d)
    (dk' : SlotModel.DataKept c d) (atS : SlotModel.SysTransition.AtSchedule t)
    (tram : t.ram = memStore (view c).ram (SlotModel.SysTransition.raxCell i) (view c).regs[0])
    (mt : Matches t (view d)) :
    Pick w e sig b j n i ip (view c).regs[0] cost l' d ∧ Assembly.Slice.UserResources w d ∧
      Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external := by
  obtain ⟨k,a,pre,ent,body,desc,keep,kp,dk,same,mx,words⟩ := rp.route
  have hw := ent.selected.ready.world
  have o := ent.origin
  have steps : Span e sig (SlotModel.KernelChecked w e sig) l c l' d :=
    reply.map fun _ _ _ _ _ s => s.1.kernel
  have frT : Frame (FreshKeep i) (view c).ram t.ram := by
    rw [tram]
    have ra := SlotModel.SysTransition.rax_nat i
    have tf := procTF_nat i
    have hi := i.isLt
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro q hq lo hi'
    have out := hq.2.1.1
    unfold OutsideTF Window at out
    rw [tf] at out
    omega
  have keepAD : Frame (FreshKeep i) a.cpu.external d.cpu.external :=
    keep.trans (frT.trans (mt.mem.mono fun _ hp => hp.1))
  have keepJ : Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1).trans keepAD
  have guardsJ : Frame GuardBytes (traceWith e sig b j).cpu.external d.cpu.external :=
    FreshKeep.guards keepJ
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
    ⟨rd,kc,sel.system.transfer kAD.regs,rd.image sel.image (FreshKeep.tables keepAD),
      kAD.root.trans sel.root,SlotModel.KernelChecked.memory steps rp.ready rd kp' rp.memory,
      by rw [dAD.debugctl]; exact sel.off⟩
  have sa : ScheduledAnswer w e (traceWith e sig b) j i (view c).regs[0] d :=
    ⟨seld,dAD.ordinary ent.data,ans⟩
  have stateAD (v : Fin 16) : SlotModel.Schedule.stateWord d.cpu.external v =
      SlotModel.Schedule.stateWord a.cpu.external v :=
    (FreshKeep.word keepAD v (off := 688) (k := 4) (by decide) (by decide)).load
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
  have liveA : Transport.live ProcessRun.lm a i := by
    have eq : (ProcessRun.field a i ProcessRun.lm.procStateOff).toBitVec = 1 :=
      (ProcessRun.field_load a i (off := 688) (by decide)).symm.trans (stateJA.trans runJ)
    change ProcessRun.field a i ProcessRun.lm.procStateOff = 1 ∨ _
    exact .inl (UInt32.toBitVec_inj.mp eq)
  have rtd : FsRun.RuntimeTables w d.cpu.external := by
    have rT : FsRun.RuntimeTables w t.ram := by
      rw [tram]
      exact SlotModel.FsRecovery.SysClose.returned_tables rp.tables i _
    exact rT.frame (mt.mem.mono fun _ hp => FsRun.Records.input hp)
  have filesCD : Frame Registry.fileBytes c.cpu.external d.cpu.external :=
    reply.fold (fun _ z => Frame Registry.fileBytes c.cpu.external z.cpu.external) (.refl _)
      fun _ _ _ _ prev _ s => prev.trans (s.1.frame.mono kept_files)
  have path : Span e sig (Tick w e sig b) k a l' d :=
    body.trans (reply.map fun _ _ _ _ _ s => .inr (.inl s))
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨rolesK,chK⟩ := call.pidRegistry pre ch
  have fixK := ProcessDescriptors.Fixed.pidRegistry call pre src.user.system.fixed
  have leK := SlotModel.FaultDispatch.RolesCut.span_le pre
  have roles := SlotModel.FaultDispatch.RolesCut.span_roles path ent.state ent.covered
    (fun hit _ => ⟨(hit.park hw).2.2.1,(hit.park hw).2.2.2.1⟩) rolesK
  have channels := FsRun.Channels.of_span chK ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩
    ent.state ent.covered path (fun _ _ _ _ hit => (hit.park hw).2.2.2.2.2)
    (same.trans (FsRun.SameChannels.of_files filesCD))
    (fun v live => by
      by_cases eq : v = i
      · subst eq; exact liveA
      · exact RunGuardCold.parkLive (nr := 0) (.inl (stateAD v)) live) roles
  have fixL := ProcessDescriptors.Fixed.of_spanC fixK ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩
    ent.state ent.covered path (fun _ _ _ _ hit => ⟨(hit.park hw).2.2.2.2.2,(hit.park hw).1.1.kernel⟩)
    (same.trans (FsRun.SameChannels.of_files filesCD))
    (fun v live => by
      by_cases eq : v = i
      · subst eq; exact liveA
      · exact RunGuardCold.parkLive (nr := 0) (.inl (stateAD v)) live) roles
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
    src.resources.keep rtd ⟨ioD,dmaD⟩ (keepJ.mono fun _ hp => resource_keep hp)
  refine ⟨⟨p,src,chk,call,⟨⟨k,a,pre,ent,path,descD⟩,by omega,sa,runD,
    (SlotModel.SysTransition.same_current guardsJ).trans o.current,⟨owner,channels⟩,rtd,cond,?_,
    FreshKeep.peers keepJ src.peers,fixL⟩⟩,ures,keepJ⟩
  intro q hq
  exact ((FreshKeep.driver keepJ) q hq).trans (call.call.frame q hq.input).symm

theorem answerLeafF (he : EnvValid c6iMetalLayout e)
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : Replied w e sig b j i ip l c) (long : j+1+cost ≤ l)
    (value : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock) :
    Resume.PlanCost e sig (NetRun.DenialVisit.Leaf HistKeptF w e sig) 14 l c (fun l' d =>
      (Pick w e sig b j n i ip (view c).regs[0] cost l' d ∧ Assembly.Slice.UserResources w d ∧
        Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external) ∧
      Frame FilterBytes c.cpu.external d.cpu.external) := by
  apply (replyLeafPlanF (l := l) he rp.reply rp.top rp.state value rp.ready rp.kernel).weaken
  rintro l' d ⟨⟨reply,lo,rd,kc,kp',dk',t,atS,tram,mt⟩,filter⟩
  exact ⟨answerPost p src chk call rp long reply lo rd kc kp' dk' atS tram mt,filter⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitStatPath
