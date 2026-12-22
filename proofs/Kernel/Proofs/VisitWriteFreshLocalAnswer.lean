import Kernel.Proofs.VisitWriteFreshAnswer
import Kernel.Proofs.RunGuardFreshReadEntry
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Commons)
open Assembly.Slice (CheckedTick LaterUser PeerState)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry ScheduledAnswer AnswerAt
  AnswerWords GuardBytes)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j n cost l : Nat} {i : Fin 16} {ip : Addr}

open Kernel.Proofs.Direct.NetRun.DenialVisit (Leaf)
open SlotModel.SysTransition.Driver.Framed (Words)

theorem dispatchFilter {a h : PlatformState} {k nr : Nat} {x y : View}
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y nr 0x200cae x) (mt : Matches x (view h)) :
    Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external h.cpu.external := by
  have inp (q : Addr) (hq : Window 0x62a9c0 22 q) : Inputs q :=
    Words.input q (.inr (.inr (.inr (.inr (.inr hq)))))
  refine (ent.frame.mono inp).trans ((toEntry fresh hd mt).mono ?_)
  intro q hq
  refine ⟨inp q hq,?_⟩
  unfold SlotModel.SysTransition.OutsideCall OutsideTF Window
  rw [procTF_nat]
  unfold Window at hq
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem replyFilter {t : View} {d : PlatformState}
    (tram : t.ram = memStore (view c).ram (SlotModel.SysTransition.raxCell i) (view c).regs[0])
    (mt : Matches t (view d)) :
    Frame (Window 0x62a9c0 22) c.cpu.external d.cpu.external := by
  refine Frame.trans ?_ (mt.mem.mono fun q hq =>
    Words.input q (.inr (.inr (.inr (.inr (.inr hq))))))
  rw [tram]
  have := SlotModel.SysTransition.rax_nat i
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro q hq lo hi
  unfold Window at hq
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem replyKeep {t : View} {d : PlatformState}
    (tram : t.ram = memStore (view c).ram (SlotModel.SysTransition.raxCell i) (view c).regs[0])
    (mt : Matches t (view d)) :
    Frame (FreshKeep i) c.cpu.external d.cpu.external := by
  refine Frame.trans (m' := t.ram) ?_ (mt.mem.mono fun _ hp => hp.1)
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

theorem answerFilter (he : EnvValid c6iMetalLayout e)
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : Replied w e sig b j i ip l c) (long : j+1+cost ≤ l)
    (value : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock) :
    Resume.PlanCost e sig (Leaf HistKept w e sig) 14 l c (fun l' d =>
      Pick w e sig b j n i ip (view c).regs[0] cost l' d ∧ Assembly.Slice.UserResources w d ∧
      Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external ∧
      Frame (Window 0x62a9c0 22) c.cpu.external d.cpu.external) := by
  obtain ⟨k,a,pre,ent,body,desc,keep,kp,dk,same,mx,words⟩ := rp.route
  have hw := ent.selected.ready.world
  have o := ent.origin
  apply (replyPlan (l := l) he rp.reply rp.top rp.state value rp.ready rp.kernel).weaken
  rintro l' d ⟨reply,lo,rd,kc,kp',dk',t,atS,tram,mt⟩
  have steps : Span e sig (SlotModel.KernelChecked w e sig) l c l' d :=
    reply.map fun _ _ _ _ _ s => s.1.kernel
  have keepAD : Frame (FreshKeep i) a.cpu.external d.cpu.external :=
    keep.trans (replyKeep tram mt)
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
    (SlotModel.Kill.role_words ((FreshKeep.guards keepAD).mono fun _ hp => .inr hp) v).1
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
  have roles := SlotModel.FaultDispatch.RolesCut.span_roles path ent.state ent.covered
    (fun hit _ => ⟨(hit.park hw).2.2.1,(hit.park hw).2.2.2.1⟩) rolesK
  have leK := SlotModel.FaultDispatch.RolesCut.span_le pre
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
    FreshKeep.peers keepJ src.peers,fixL⟩⟩,ures,keepJ,replyFilter tram mt⟩
  intro q hq
  exact ((FreshKeep.driver keepJ) q hq).trans (call.call.frame q hq.input).symm

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
