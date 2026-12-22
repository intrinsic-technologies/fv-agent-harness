import Kernel.Proofs.RunGuardFreshEndAt
import Kernel.Proofs.FsSyscallReleaseAvoid
import Kernel.Proofs.RunGuardFreshKeepPoll
import Kernel.Proofs.RunGuardFreshBlocked
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {o : StepObs}

def WideTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Check :=
  fun t x y o => Tick w e sig b t x y o ∨
    ∃ U, Registry.PC.Avoid.Step (SlotModel.FsRecovery.Close.ReleaseP U) w e sig t x y o

theorem WideTick.lite (hw : valid w) (h : WideTick w e sig b k x y o) :
    Assembly.Slice.CheckedTick w e sig b k x y o ∧ ProcessRun.RoleStep x y ∧ Registry.PC.skip x ∧
      RunService.GuardedCpu w e sig k x y o := by
  rcases h with t | ⟨_,av⟩
  · have p := t.park hw
    exact ⟨p.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1⟩
  · have s := Assembly.Slice.StrongTick.avoid av (fun _ hp => .inl hp) b
    exact ⟨s.1.1,ProcessRun.RoleStep.frame (av.1.frame.mono fun _ hp => .inl hp),av.2,
      (Altered.Step.ofAvoid av fun _ hp => .inl hp).guarded hw⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Commons)
open Assembly.Slice (CheckedTick LaterUser PeerState)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry ScheduledAnswer slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b d : PlatformState} {j n cost l : Nat} {i : Fin 16} {ip r : Addr}

structure WidePost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip r : Addr) (cost l : Nat)
    (d : PlatformState) : Prop where
  route : ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧ Span e sig (WideTick w e sig b) k a l d ∧
    UserRun.TableFrame a d
  long : j+1+cost ≤ l
  answer : ScheduledAnswer w e (traceWith e sig b) j i r d
  runnable : ProcessRun.field d i ProcessRun.lm.procStateOff = 1
  current : ramReadU32 d.cpu.external ProcessRun.lm.currentSlotAddr = i.val.toUInt32
  channels : ∃ owner, FsRun.Channels (traceWith e sig b) l owner
  tables : FsRun.RuntimeTables w d.cpu.external
  conditions : UserRun.Conditions w sig l d
  driver : Frame RunService.DriverWord (traceWith e sig b (j+1)).cpu.external d.cpu.external
  peers : PeerState i d
  fixed : ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) l

structure WidePick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (i : Fin 16) (ip r : Addr) (cost l : Nat)
    (d : PlatformState) : Prop where
  entry : Here w e sig b (j+1) (traceWith e sig b (j+1))
  caller : LaterUser w e sig b j (traceWith e sig b j) i
  checked : UserRun.Checked w e sig b j (traceWith e sig b j) i
  call : IssuedCall w e sig b j i n ip
  post : WidePost w e sig b j i ip r cost l d

theorem WidePick.ticks (p : WidePick w e sig b j n i ip r cost l d) :
    Span e sig (CheckedTick w e sig b) (j+1) (traceWith e sig b (j+1)) l d := by
  obtain ⟨_,_,pre,_,body,_⟩ := p.post.route
  exact (pre.map (Q := CheckedTick w e sig b)
    fun _ _ _ _ _ hit => ⟨hit.tick b,KeyHandoff.GuardCheck.pid hit⟩).trans
    (body.map fun _ _ _ _ _ s => (s.lite p.entry.boot.1).1)

theorem WidePick.commons (p : WidePick w e sig b j n i ip r cost l d) :
    Commons w e sig b l d ∧ RunService.Registration e sig b l d := by
  obtain ⟨k,a,pre,ent,body,desc⟩ := p.post.route
  have hb := p.entry.boot
  have src := p.caller.user
  obtain ⟨dev,regs⟩ := src.system.device.covered hb p.checked p.call.covered p.caller.registered
  obtain ⟨owner,ch⟩ := src.system.channels
  obtain ⟨rolesK,_⟩ := p.call.pidRegistry pre ch
  have guarded := (pre.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ _ s => s.guarded hb.1).trans
    (body.map fun _ _ _ _ _ s => (s.lite hb.1).2.2.2)
  have svc := dev.guardedInterval hb p.call.covered guarded regs
  have tablesK := pre.fold (fun _ x => UserRun.TableFrame b x) (p.call.callerTables src)
    (fun _ _ _ _ prev _ s => prev.trans s.dispatch.descriptors)
  have roles := SlotModel.FaultDispatch.RolesCut.span_roles body ent.state ent.covered
    (fun hit _ => ⟨(hit.lite hb.1).2.1,(hit.lite hb.1).2.2.1⟩) rolesK
  exact ⟨⟨roles,p.post.channels,p.post.tables.files,p.post.tables.balanced,p.post.tables.ends,
    tablesK.trans desc,p.post.answer.selected.memory,
    svc.finish (p.post.driver.mono fun _ hp => .inl hp),p.post.fixed⟩,svc.registration⟩

theorem WidePick.ready {R : PlatformState → Prop}
    (p : WidePick w e sig b j n i ip r cost l d) (positive : 0 < cost) (res : R d) :
    AnswerReady w e sig b R i r l d := by
  obtain ⟨common,reg⟩ := p.commons
  have q := p.post
  have len := q.long
  refine ⟨⟨j+1,_,cost,p.entry,positive,p.ticks,q.long⟩,
    ⟨j,by omega,p.caller.user.cpu.ready.slot.user.cpl⟩,q.answer.answer.toAtSchedule,
    ⟨_,q.answer.answer.words⟩,?_,?_,q.answer.selected,q.answer.data,q.conditions,
    common,reg,q.peers,res⟩
  · rw [SlotModel.Schedule.current,SlotModel.SysTransition.current_load,q.current]
    exact (by decide +kernel : ∀ v : Fin 16,
      v.val.toUInt32.toBitVec = (slotNum v).setWidth 32) i
  · exact (ProcessRun.field_load d i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec q.runnable)

end Kernel.Proofs.Direct.RunGuardCold.Fresh

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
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

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j n cost l : Nat} {i : Fin 16} {ip : Addr}

structure RepliedW (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) (l : Nat) (c : PlatformState) : Prop where
  route : ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧ Span e sig (WideTick w e sig b) k a l c ∧
    UserRun.TableFrame a c ∧ Frame (FreshKeepW i) a.cpu.external c.cpu.external ∧
    SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
    (FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) ∧
    ∀ k, k < 22 → WordAt c.cpu.external (Schedule.cell (procTF i) k)
      (SlotModel.SysTransition.trapWord (view a).regs k)
  reply : SlotModel.SysTransition.Reply i (view c)
  top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2
  state : memLoad (view c).ram (SlotModel.SysTransition.stateCell i) 32 = 1
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  memory : UserRun.UserMemory c.cpu.external
  prior : UserRun.Prior sig l c
  tables : FsRun.RuntimeTables w c.cpu.external
  io : SlotModel.DwordCompare.Write.Resources c.cpu.external
  dma : FlowCert.DmaBacked c.cpu.external
  channels : ∃ owner, FsRun.Channels (traceWith e sig b) l owner
  fixed : ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) l

theorem RepliedW.answer (he : EnvValid c6iMetalLayout e)
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : RepliedW w e sig b j i ip l c) (long : j+1+cost ≤ l)
    (value : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock) :
    Resume.PlanCost e sig (Tick w e sig b) 14 l c (fun l' d =>
      WidePick w e sig b j n i ip (view c).regs[0] cost l' d ∧ Assembly.Slice.UserResources w d) := by
  obtain ⟨k,a,pre,ent,body,desc,keep,kp,dk,mx,words⟩ := rp.route
  have hw := ent.selected.ready.world
  have o := ent.origin
  apply (replyPlan (b := b) (l := l) he rp.reply rp.top rp.state value rp.ready rp.kernel).weaken
  rintro l' d ⟨reply,lo,rd,kc,kp',dk',t,atS,tram,mt⟩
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
  have fixL := rp.fixed.of_span ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩
    atL covL (reply.map (Q := Tick w e sig b) fun _ _ _ _ _ s => .inr (.inl s))
    (fun _ _ _ _ hit => ⟨(hit.park hw).2.2.2.2.2,(hit.park hw).1.1.kernel⟩) (FsRun.SameChannels.of_files filesCD)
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
    FreshKeepW.peers keepJ src.peers,fixL⟩⟩,ures⟩
  intro q hq
  exact ((FreshKeepW.driver keepJ) q hq).trans (call.call.frame q hq.input).symm

end Kernel.Proofs.Direct.RunGuardCold.Fresh

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (LaterUser)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j n k l l2 : Nat} {i : Fin 16} {ip : Addr} {x y : View}

structure EndAtW (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (l : Nat) (h : PlatformState) (l2 : Nat) (c : PlatformState) : Prop where
  body : Span e sig (WideTick w e sig b) l h l2 c
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  kept : SlotModel.Kept h c
  data : SlotModel.DataKept h c
  backing : Direct.HighCert.Backing h.cpu.external c.cpu.external
  tables : UserRun.TableFrame h c
  memory : UserRun.UserMemory h.cpu.external → UserRun.UserMemory c.cpu.external
  prior : UserRun.Prior sig l h → UserRun.Prior sig l2 c
  mx : FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR
  pc : (view c).pc = 0x200cae
  sp : (view c).regs[4] = 0x123ff20
  bx : (view c).regs[3] = (view h).regs[3]
  r15 : (view c).regs[15] = (view h).regs[15]
  keep : Frame (fun q => Inputs q ∧ BodyKeep q ∧ ¬ CallerPrivate i q) h.cpu.external c.cpu.external
  files : FsRun.RuntimeTables w h.cpu.external → FsRun.RuntimeTables w c.cpu.external

theorem finishAtW {nr : Nat}
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (rd : SlotModel.Ready w e h)
    (kp : SlotModel.Kept a h) (dk : SlotModel.DataKept a h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y nr 0x200cae x) (mt : Matches x (view h))
    (en : EndAtW w e sig b i l h l2 c)
    (chan : ∃ owner, FsRun.Channels (traceWith e sig b) l2 owner)
    (fix : ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) l2) :
    RepliedW w e sig b j i ip l2 c := by
  have hw := ent.selected.ready.world
  have o := ent.origin
  have frAH : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have backing := en.backing
  have frHC : Frame (fun q => Inputs q ∧ BodyKeep q ∧ ¬ CallerPrivate i q)
      h.cpu.external c.cpu.external := en.keep
  have keepAC : Frame (FreshKeepW i) a.cpu.external c.cpu.external :=
    (frAH.mono fun _ hq => ⟨hq.1.1,hq.1.2.1⟩).trans (frHC.mono fun _ hq => ⟨hq.1.1,by
      rcases hq.1.2.2 with low | drv | pt
      · exact .inl low
      · exact .inr (.inl drv)
      · exact .inr (.inr (.inl pt)),hq.2⟩)
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k a l h :=
    hist.map fun _ _ _ _ _ s => s.1.kernel
  have rt : FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rth : FsRun.RuntimeTables w h.cpu.external :=
    rt.fields (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have rtc : FsRun.RuntimeTables w c.cpu.external :=
    en.files rth
  have res0 := src.resources
  have start := BootLayout.resourceIssued res0.io res0.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨ioH,dmaH⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2 steps
  have lay : Frame SlotModel.DwordCompare.Write.layoutByte h.cpu.external c.cpu.external :=
    frHC.mono fun q hq => by
      have lo : 0x20d000 ≤ q.toNat ∧ q.toNat < 0x20d210 := by
        rcases hq with h1 | h1
        · unfold Window at h1; omega
        · unfold Direct.UserMap.layoutArea Window at h1; omega
      have := i.isLt
      exact ⟨FsRun.Records.input ⟨lo.1,by omega⟩,.inl (by omega),by unfold CallerPrivate Window; omega⟩
  have ioC : SlotModel.DwordCompare.Write.Resources c.cpu.external :=
    ioH.keep lay fun q _ hq => backing q hq
  have dmaC : FlowCert.DmaBacked c.cpu.external := fun q hq => backing q (dmaH q hq)
  have pushFrame : Frame FsRun.Records y.ram x.ram := by
    rw [hd.mem,SlotModel.SysTransition.pushed,fresh.spAt]
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro q hq lo hi
    change 0x123ff10 ≤ q.toNat at lo
    exact Nat.not_le_of_lt (Nat.lt_trans hq.2 (by decide)) lo
  have lowYC : Frame (fun q => (0x20d000 ≤ q.toNat ∧ q.toNat < 0x211d60) ∧ ¬ CallerPrivate i q)
      y.ram c.cpu.external :=
    ((pushFrame.mono fun _ hq => ⟨hq.1.1,by have := hq.1.2; omega⟩).trans
      (mt.mem.mono fun _ hq => FsRun.Records.input ⟨hq.1.1,by have := hq.1.2; omega⟩)).trans
      (frHC.mono fun _ hq => ⟨FsRun.Records.input ⟨hq.1.1,by have := hq.1.2; omega⟩,.inl hq.1.2,hq.2⟩)
  have words : ∀ t, t < 22 → WordAt c.cpu.external (Schedule.cell (procTF i) t)
      (SlotModel.SysTransition.trapWord (view a).regs t) := by
    intro t ht
    have tf := procTF_nat i
    have hi := i.isLt
    apply (fresh.words t ht).frame lowYC
    intro q hq
    have ck : (Schedule.cell (procTF i) t).toNat = (procTF i).toNat + 8*t :=
      addr_sum _ _ (by omega)
    unfold CallerPrivate Window
    rw [addr_sum _ _ (by omega)]
    omega
  have stateY : memLoad y.ram (SlotModel.SysTransition.stateCell i) 32 = 1 :=
    SlotModel.FsRecovery.SysClose.fresh_ready o fresh
  have stateC : memLoad (view c).ram (SlotModel.SysTransition.stateCell i) 32 = 1 := by
    have st := SlotModel.SysTransition.state_nat i
    have hi := i.isLt
    exact (lowYC.load ⟨by omega,by omega,fun _ lo hi' => ⟨⟨by omega,by omega⟩,by
      unfold CallerPrivate Window; omega⟩⟩).trans stateY
  have rep : SlotModel.SysTransition.Reply i (view c) := by
    refine ⟨en.pc,en.sp,?_,?_⟩
    · rw [en.bx,mt.regs,hd.keep 3 (by decide) (by decide)]; exact fresh.bx
    · rw [en.r15,mt.regs,hd.keep 15 (by decide) (by decide)]; exact fresh.stride
  have topH : memLoad (view h).ram 0x123ff48 64 = 0x2070b2 := by
    have s1 : memLoad (view h).ram 0x123ff48 64 = memLoad x.ram 0x123ff48 64 :=
      mt.mem.load (by direct_bounds)
    rw [s1,hd.mem,SlotModel.SysTransition.pushed]
    refine (read_past _ _ _ _ _ ?_).trans fresh.ret.read
    rw [fresh.spAt]; decide
  have top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2 :=
    (frHC.load ⟨by decide,by decide,fun q lo hi' => ⟨(Or.inl (Or.inr (Or.inl ⟨by
        simp only [BitVec.reduceToNat] at lo hi'; omega,by
        simp only [BitVec.reduceToNat] at lo hi'; omega⟩)) : Inputs q),.inr (.inr (.inr ⟨by
        simp only [BitVec.reduceToNat] at lo; omega,by
        simp only [BitVec.reduceToNat] at hi'; omega⟩)),by
        have := i.isLt
        unfold CallerPrivate Window
        simp only [BitVec.reduceToNat] at lo
        omega⟩⟩).trans topH
  have memH : UserRun.UserMemory h.cpu.external :=
    SlotModel.KernelChecked.memory steps ent.selected.ready rd kp ent.selected.memory
  have mxH : h.cpu.MXCSR = a.cpu.MXCSR :=
    hist.fold (fun _ z => z.cpu.MXCSR = a.cpu.MXCSR) rfl fun _ _ _ _ prev _ s => s.1.mxcsr.trans prev
  refine ⟨⟨k,a,pre,ent,?_,(UserRun.TableFrame.block steps).trans
      en.tables,keepAC,kp.trans en.kept,dk.trans en.data,
      fun v => en.mx (by rw [mxH]; exact v),words⟩,rep,top,stateC,
    en.ready,en.kernel,en.memory memH,en.prior (ent.conditions.prior.block steps),
    rtc,ioC,dmaC,chan,fix⟩
  exact (hist.map fun _ _ _ _ _ s => .inl (.inr (.inl s))).trans en.body

end Kernel.Proofs.Direct.RunGuardCold.Fresh

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Commons)
open Assembly.Slice (CheckedTick LaterUser PeerState)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry AnswerWords GuardBytes slotNum)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j n cost l : Nat} {i : Fin 16} {ip : Addr}

theorem RepliedW.blocked
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : RepliedW w e sig b j i ip l c) (pos : 0 < cost) (long : j+1+cost ≤ l)
    (eligible : Assembly.Slice.RetryNumber (regRax (traceWith e sig b j).cpu))
    (block : (view c).regs[0] = KernelObjects.Dispatch.kBlock) :
    Blocked.Ready w e sig b i j l c := by
  obtain ⟨k,a,pre,ent,body,desc,keep,kp,dk,mx,words⟩ := rp.route
  have hb := p.boot
  have hw := hb.1
  have o := ent.origin
  have keepJ : Frame (FreshKeepW i) (traceWith e sig b j).cpu.external c.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1.1).trans keep
  have guardsJ : Frame GuardBytes (traceWith e sig b j).cpu.external c.cpu.external :=
    FreshKeepW.guards keepJ
  have retry : Assembly.Slice.ParkedRetry i (traceWith e sig b j) c.cpu.external := by
    obtain ⟨ax,_,dx,_,si,di,_,_,_⟩ := Direct.SysTransition.saved_arguments
      (traceWith e sig b j).cpu ip
    have saved := words
    rw [o.regs] at saved
    exact ⟨⟨(saved 14 (by decide)).read.trans ax,(saved 9 (by decide)).read.trans di,
      (saved 10 (by decide)).read.trans si,(saved 11 (by decide)).read.trans dx⟩,eligible⟩
  have answerWords : AnswerWords i (view a) (SlotModel.SysTransition.trapWord (view a).regs 14)
      c.cpu.external := by
    intro t ht
    by_cases h14 : t = 14
    · subst h14
      rw [ite_eq_left rfl]
      exact words 14 ht
    · rw [ite_eq_right h14]
      exact words t ht
  have stateAC (v : Fin 16) : SlotModel.Schedule.stateWord c.cpu.external v =
      SlotModel.Schedule.stateWord a.cpu.external v :=
    (FreshKeepW.word keep v (off := 688) (k := 4) (by decide) (by decide)).load
      ⟨(ProcessRun.field_workspace v (off := 688) (n := 4) (by decide)).1,
        (ProcessRun.field_workspace v (off := 688) (n := 4) (by decide)).2.1,fun _ lo hi => ⟨lo,hi⟩⟩
  have stateJA : SlotModel.Schedule.stateWord a.cpu.external i =
      SlotModel.Schedule.stateWord (traceWith e sig b j).cpu.external i :=
    ent.frame.load ((ProcessRun.field_workspace i (off := 688) (n := 4) (by decide)).mono
      fun _ hp => (Or.inl hp : Inputs _))
  have runJ : SlotModel.Schedule.stateWord (traceWith e sig b j).cpu.external i = 1 :=
    (ProcessRun.field_load (traceWith e sig b j) i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec o.runnable)
  have sel := ent.selected
  have seld : SlotModel.Selected w e i c :=
    ⟨rp.ready,rp.kernel,sel.system.transfer kp.regs,rp.ready.image sel.image (FreshKeepW.tables keep),
      kp.root.trans sel.root,rp.memory,by rw [dk.debugctl]; exact sel.off⟩
  have path : Span e sig (WideTick w e sig b) k a l c := body
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨rolesK,_⟩ := call.pidRegistry pre ch
  have roles := SlotModel.FaultDispatch.RolesCut.span_roles path ent.state ent.covered
    (fun hit _ => ⟨(hit.lite hw).2.1,(hit.lite hw).2.2.1⟩) rolesK
  have leK := SlotModel.FaultDispatch.RolesCut.span_le pre
  obtain ⟨ownerL,channels⟩ := rp.channels
  obtain ⟨dev,regs⟩ := src.user.system.device.covered hb chk call.covered src.registered
  have guarded := (pre.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ _ s => s.guarded hw).trans
    (path.map fun _ _ _ _ _ s => (s.lite hw).2.2.2)
  have svc := dev.guardedInterval hb call.covered guarded regs
  have tablesK := pre.fold (fun _ x => UserRun.TableFrame b x) (call.callerTables src.user)
    (fun _ _ _ _ prev _ s => prev.trans s.dispatch.descriptors)
  have driver : Frame RunService.DriverWord (traceWith e sig b (j+1)).cpu.external c.cpu.external :=
    fun q hq => ((FreshKeepW.driver keepJ) q hq).trans (call.call.frame q hq.input).symm
  have common : Commons w e sig b l c :=
    ⟨roles,⟨ownerL,channels⟩,rp.tables.files,rp.tables.balanced,rp.tables.ends,tablesK.trans desc,
      rp.memory,svc.finish (driver.mono fun _ hp => .inl hp),rp.fixed⟩
  have ticks : Span e sig (CheckedTick w e sig b) (j+1) (traceWith e sig b (j+1)) l c :=
    (pre.map (Q := CheckedTick w e sig b)
      fun _ _ _ _ _ hit => ⟨hit.tick b,KeyHandoff.GuardCheck.pid hit⟩).trans
      (path.map fun _ _ _ _ _ s => (s.lite hw).1)
  refine ⟨⟨j+1,_,cost,p,pos,ticks,long⟩,⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,rp.reply,
    rp.top,block,?_,?_,retry,⟨view a,_,answerWords⟩,seld,dk.ordinary ent.data,
    ⟨⟨rp.ready.present,rp.ready.precise⟩,⟨by rw [rp.kernel.ss]; rfl,by rw [rp.kernel.ss]; rfl,
      mx ent.conditions.mxcsr⟩,rp.prior,desc.gdt ent.conditions.gdt⟩,
    common,svc.registration,FreshKeepW.peers keepJ src.peers,
    src.resources.keep rp.tables ⟨rp.io,rp.dma⟩ (keepJ.mono fun _ hp => resource_keepW hp)⟩
  · rw [SlotModel.Schedule.current,SlotModel.SysTransition.current_load,
      SlotModel.SysTransition.same_current guardsJ,o.current]
    exact (by decide +kernel : ∀ v : Fin 16,
      v.val.toUInt32.toBitVec = (slotNum v).setWidth 32) i
  · exact (stateAC i).trans (stateJA.trans runJ)

end Kernel.Proofs.Direct.RunGuardCold.Fresh

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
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

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j n cost l : Nat} {i : Fin 16} {ip : Addr}

theorem channelsOf {k : Nat} {a : PlatformState} (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a) (body : Span e sig (Tick w e sig b) k a l c)
    (keep : Frame (FreshKeepW i) a.cpu.external c.cpu.external)
    (same : FsRun.SameChannels a.cpu.external c.cpu.external) :
    ∃ owner, FsRun.Channels (traceWith e sig b) l owner := by
  have hw := ent.selected.ready.world
  have o := ent.origin
  have stateAC (v : Fin 16) : SlotModel.Schedule.stateWord c.cpu.external v =
      SlotModel.Schedule.stateWord a.cpu.external v :=
    (FreshKeepW.word keep v (off := 688) (k := 4) (by decide) (by decide)).load
      ⟨(ProcessRun.field_workspace v (off := 688) (n := 4) (by decide)).1,
        (ProcessRun.field_workspace v (off := 688) (n := 4) (by decide)).2.1,fun _ lo hi => ⟨lo,hi⟩⟩
  have stateJA : SlotModel.Schedule.stateWord a.cpu.external i =
      SlotModel.Schedule.stateWord (traceWith e sig b j).cpu.external i :=
    ent.frame.load ((ProcessRun.field_workspace i (off := 688) (n := 4) (by decide)).mono
      fun _ hp => (Or.inl hp : Inputs _))
  have runJ : SlotModel.Schedule.stateWord (traceWith e sig b j).cpu.external i = 1 :=
    (ProcessRun.field_load (traceWith e sig b j) i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec o.runnable)
  have liveA : Transport.live ProcessRun.lm a i := by
    have eq : (ProcessRun.field a i ProcessRun.lm.procStateOff).toBitVec = 1 :=
      (ProcessRun.field_load a i (off := 688) (by decide)).symm.trans (stateJA.trans runJ)
    change ProcessRun.field a i ProcessRun.lm.procStateOff = 1 ∨ _
    exact .inl (UInt32.toBitVec_inj.mp eq)
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨rolesK,chK⟩ := call.pidRegistry pre ch
  have roles := SlotModel.FaultDispatch.RolesCut.span_roles body ent.state ent.covered
    (fun hit _ => ⟨(hit.park hw).2.2.1,(hit.park hw).2.2.2.1⟩) rolesK
  have leK := SlotModel.FaultDispatch.RolesCut.span_le pre
  have channels := FsRun.Channels.of_span chK ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩
    ent.state ent.covered body (fun _ _ _ _ hit => (hit.park hw).2.2.2.2.2) same
    (fun v live => by
      by_cases eq : v = i
      · subst eq; exact liveA
      · exact RunGuardCold.parkLive (nr := 0) (.inl (stateAC v)) live) roles
  exact ⟨owner,channels⟩

theorem fixedOf {k : Nat} {a : PlatformState} (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a) (body : Span e sig (Tick w e sig b) k a l c)
    (same : FsRun.SameChannels a.cpu.external c.cpu.external) :
    ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) l := by
  have hw := ent.selected.ready.world
  have leK := SlotModel.FaultDispatch.RolesCut.span_le pre
  exact (ProcessDescriptors.Fixed.pidRegistry call pre src.user.system.fixed).of_span
    ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩
    ent.state ent.covered body (fun _ _ _ _ hit => ⟨(hit.park hw).2.2.2.2.2,(hit.park hw).1.1.kernel⟩) same

end Kernel.Proofs.Direct.RunGuardCold.Fresh
