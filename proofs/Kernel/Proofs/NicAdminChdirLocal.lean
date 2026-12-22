import Kernel.Proofs.NicAdminChdirFilter
import Kernel.Proofs.VisitMkdirLocal
import Kernel.Proofs.RunGuardFreshCwd
import Kernel.Proofs.RoleLoaderDebugProtected
import Kernel.Proofs.EgressRunPassive
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitChdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Commons)
open Assembly.Slice (CheckedTick LaterUser PeerState)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry ScheduledAnswer AnswerAt
  AnswerWords GuardBytes)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Leaf Widen)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes HistKeptF fileLeafF leafHistoryF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j n cost l : Nat} {i : Fin 16} {ip : Addr}

theorem answerLeafFCwd (he : EnvValid c6iMetalLayout e)
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : RepliedCwd w e sig b j i ip l c) (long : j+1+cost ≤ l)
    (value : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock) :
    Resume.PlanCost e sig (Leaf HistKeptF w e sig) 14 l c (fun l' d =>
      Pick w e sig b j n i ip (view c).regs[0] cost l' d ∧ Assembly.Slice.UserResources w d ∧
      Frame (FreshKeepCwd i) (traceWith e sig b j).cpu.external d.cpu.external ∧
      d.cpu.CPL = 0 ∧ Frame FilterBytes c.cpu.external d.cpu.external) := by
  obtain ⟨k,a,pre,ent,body,desc,keep,kp,dk,same,mx,words⟩ := rp.route
  have hw := ent.selected.ready.world
  have o := ent.origin
  apply (VisitMkdir.replyLeafF (l := l) he rp.reply rp.top rp.state value rp.ready
    rp.kernel).weaken
  rintro l' d ⟨⟨reply,lo,rd,kc,kp',dk',t,atS,tram,mt⟩,filt⟩
  have steps : Span e sig (SlotModel.KernelChecked w e sig) l c l' d :=
    reply.map fun _ _ _ _ _ s => s.1.kernel
  have frT : Frame (FreshKeepCwd i) (view c).ram t.ram := by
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
  have keepAD : Frame (FreshKeepCwd i) a.cpu.external d.cpu.external :=
    keep.trans (frT.trans (mt.mem.mono fun _ hp => hp.1.1))
  have keepJ : Frame (FreshKeepCwd i) (traceWith e sig b j).cpu.external d.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1.1).trans keepAD
  have guardsJ : Frame GuardBytes (traceWith e sig b j).cpu.external d.cpu.external :=
    FreshKeepCwd.guards keepJ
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
    ⟨rd,kc,sel.system.transfer kAD.regs,rd.image sel.image (FreshKeepCwd.tables keepAD),
      kAD.root.trans sel.root,SlotModel.KernelChecked.memory steps rp.ready rd kp' rp.memory,
      by rw [dAD.debugctl]; exact sel.off⟩
  have sa : ScheduledAnswer w e (traceWith e sig b) j i (view c).regs[0] d :=
    ⟨seld,dAD.ordinary ent.data,ans⟩
  have stateAD (v : Fin 16) : SlotModel.Schedule.stateWord d.cpu.external v =
      SlotModel.Schedule.stateWord a.cpu.external v :=
    (FreshKeepCwd.word keepAD v (off := 688) (k := 4) (by decide) (by decide)
      (.inr (.inl (by decide)))).load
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
  have cwdD : (memLoad d.cpu.external (ProcessRun.fieldAddr i 724) 32).toNat < 256 := by
    have rd724 := ProcessRun.field_workspace i (off := 724) (n := 4) (by decide)
    have frCT : Frame (Window (ProcessRun.fieldAddr i 724).toNat 4) (view c).ram t.ram := by
      rw [tram]
      have ra := SlotModel.SysTransition.rax_nat i
      have fd := ProcessRun.field_nat i (off := 724) (by decide)
      have hi := i.isLt
      refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
      intro q hq lo hi'
      unfold Window at hq
      omega
    have frCD : Frame (Window (ProcessRun.fieldAddr i 724).toNat 4) (view c).ram d.cpu.external :=
      frCT.trans (mt.mem.mono fun q hq => (Or.inl (rd724.2.2 q hq.1 hq.2) : Inputs q))
    have eq : memLoad d.cpu.external (ProcessRun.fieldAddr i 724) 32 =
        memLoad c.cpu.external (ProcessRun.fieldAddr i 724) 32 :=
      frCD.load ⟨rd724.1,rd724.2.1,fun q lo hi' => ⟨lo,hi'⟩⟩
    rw [eq]
    exact rp.cwd
  have ures : Assembly.Slice.UserResources w d :=
    resourcesCwd src.resources rtd ⟨ioD,dmaD⟩
      (keepJ.mono fun _ hp => resource_keepCwd hp.1 hp.2) cwdD
  refine ⟨⟨p,src,chk,call,⟨⟨k,a,pre,ent,path,descD⟩,by omega,sa,runD,
    (SlotModel.SysTransition.same_current guardsJ).trans o.current,⟨owner,channels⟩,rtd,cond,?_,
    FreshKeepCwd.peers keepJ src.peers,fixL⟩⟩,ures,keepJ,rd.core.priv,filt⟩
  intro q hq
  exact ((FreshKeepCwd.driver keepJ) q hq).trans (call.call.frame q hq.input).symm

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitChdir

namespace Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitChdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (field lm)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry OutsideCall)
open SlotModel.FsRun.FamilyFiles (AllowedEntry allowedEntry)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes HistKeptF fileLeafF leafHistoryF)
open RunGuardCold.Fresh (HistKept EndAt EndAtCwd Replied RepliedCwd FreshKeep FreshKeepCwd
  CallerPrivate CallerPrivateCwd finishAt finishAtCwd keep_low)
open NetRun.DenialVisit (Leaf Widen DebugProtection PhysicalEntry PhysicalTick PassiveEffects
  VisitInvariant ServiceVisits LocalRow transferHeld)
open SlotModel.ProcessRun (fdBytes)
open Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

def FinalCwd (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Fin 16) : Resume.Post := fun l d =>
  (AnswerStop w e sig b j i l d ∧ d.cpu.CPL = 0 ∧
    Frame (FreshKeepCwd i) (traceWith e sig b j).cpu.external d.cpu.external) ∧
  SlotModel.Schedule.stateWord d.cpu.external i = 1 ∧
    Frame FilterBytes (traceWith e sig b j).cpu.external d.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n m : Nat} {i : Fin 16} {ip : Addr} {B : Check}

omit [Kernel.Proofs.NetworkConfig] in
theorem localPeerFdsCwd {m0 r : Ram} {v : Fin 16} (fr : Frame (FreshKeepCwd i) m0 r)
    (ne : v ≠ i) : Frame (fdBytes v) m0 r := by
  apply fr.mono
  intro p hp
  have distinct : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have := i.isLt
  have := v.isLt
  unfold fdBytes Direct.Window at hp
  refine ⟨keep_low (SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)) ?_ (by omega),?_⟩
  · unfold OutsideCall OutsideTF Direct.Window
    rw [procTF_nat]
    by_cases lt : i.val ≤ v.val <;> omega
  · unfold CallerPrivateCwd CallerPrivate Direct.Window
    by_cases lt : i.val ≤ v.val <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem txKeep {m0 r : Ram} (fr : Frame (FreshKeepCwd i) m0 r) :
    Frame Direct.EgressRun.TxIndices m0 r := by
  apply fr.mono
  intro p hp
  have r0 : 0x62a9e4 ≤ p.toNat ∧ p.toNat < 0x62a9e4 + 4 := hp
  have := i.isLt
  refine ⟨⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),?_,
    .inr (.inl ⟨by omega,by omega⟩)⟩,?_⟩
  · unfold OutsideCall OutsideTF Direct.Window
    rw [procTF_nat]
    omega
  · unfold CallerPrivateCwd CallerPrivate Direct.Window
    omega

theorem FinalCwd.frames {l : Nat} {d : PlatformState} (h : FinalCwd w e sig b j i l d) :
    Frame RunService.DriverWord (traceWith e sig b j).cpu.external d.cpu.external ∧
      Frame Direct.EgressRun.TxIndices (traceWith e sig b j).cpu.external d.cpu.external :=
  ⟨RunGuardCold.Fresh.FreshKeepCwd.driver h.1.2.2,txKeep h.1.2.2⟩

theorem allowedPlanFCwd {rr land : Addr} {depth : Nat} (call : IssuedCall w e sig b j i n ip)
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (nr : regRax (traceWith e sig b j).cpu = rr) (inRange : rr.toNat < 36) (ordinary : rr ≠ 19)
    (route : SlotModel.SysTransition.Driver.Framed.Safe.Route 0x2082af land rr depth)
    (jump : SlotModel.SysTransition.Driver.Framed.Safe.TailCall land
      (SlotModel.SysTransition.handler rr.toNat))
    (cap : field (traceWith e sig b j) i lm.procFsCapOff ≠ 0)
    (body : ∀ {k a l h y x},
      Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a →
      AtDispatchEntry w e sig b j i ip k a →
      Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h →
      SlotModel.SysTransition.Fresh i (view a) y →
      SlotModel.SysTransition.Handler y rr.toNat 0x200cae x → Matches x (view h) →
      AllowedEntry i (view h) → SlotModel.Ready w e h → SlotModel.KernelState h →
      restricted w h.cpu.external →
      ∃ cost, 0 < cost ∧ Resume.PlanCost e sig B cost l h (fun t c =>
        (EndAt w e sig b l h t c ∨ EndAtCwd w e sig b i l h t c) ∧
          (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
          Frame FilterBytes h.cpu.external c.cpu.external)) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (VisitMkdir.VisitTick B w e sig) cost (j+1)
      (traceWith e sig b (j+1)) (FinalCwd w e sig b j i) := by
  have he := call.env
  have hw : valid w := p.boot.1
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  have plan1 : Resume.PlanCost e sig (VisitMkdir.VisitTick B w e sig) (c0+(162+((9+depth)+2)))
      (j+1) (traceWith e sig b (j+1)) (fun l h => ∃ k a,
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h ∧
        SlotModel.Ready w e h ∧ SlotModel.KernelState h ∧ SlotModel.Kept a h ∧
        SlotModel.DataKept a h ∧ Frame FilterBytes a.cpu.external h.cpu.external ∧
        ∃ x y, SlotModel.SysTransition.Fresh i (view a) y ∧
          SlotModel.SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x ∧
          Matches x (view h)) := by
    refine (first.history.map (Q := VisitMkdir.VisitTick B w e sig)
      fun _ _ _ _ _ hit => .inl (.inl (.inl hit))).bind ?_
    rintro k a ⟨pre0,_,ent⟩
    apply ((Registry.PC.Avoid.followOther (sig := sig) (i := k)
      (Widen.input HistKeptF.input) (SlotModel.kernelHandler he)
      ent.selected.ready ent.selected.kernel
      (fileLeafF (SlotModel.FsRun.VisitMkdir.Framed.routedFile ent.origin nr inRange ordinary
        route jump)) (.refl _)).history.map (Q := VisitMkdir.VisitTick B w e sig)
      fun _ _ _ _ _ s => .inl (.inr (NetRun.DenialVisit.RowLeaf.fixed (P := HistKeptF) s))).weaken
    rintro l h ⟨span,_,rd,kc,kp,dk,_,x,⟨y,fresh,hd⟩,mt⟩
    exact ⟨k,a,pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1,ent,
      span.map fun _ _ _ _ _ hit => leafHistoryF hit,rd,kc,kp,dk,
      SlotModel.FsRun.FamilyFiles.VisitStatPath.Span.filter
      (fun hit => SlotModel.FsRun.FamilyFiles.VisitStatPath.Leaf.filter (fun _ hp => .inr hp) hit)
      span,x,y,fresh,hd,mt⟩
  obtain ⟨m,path⟩ := RunGuardCold.Cost.bindVariable plan1
    (S := fun l c => (Replied w e sig b j i ip l c ∨ RepliedCwd w e sig b j i ip l c) ∧
      (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Frame FilterBytes (traceWith e sig b j).cpu.external c.cpu.external) (by
    rintro l h ⟨k,a,pre,ent,hist,rd,kc,kp,dk,fd,x,y,fresh,hd,mt⟩
    rw [nr] at hd
    have ticks : Span e sig (RunGuardCold.Fresh.Tick w e sig b) (j+1) (traceWith e sig b (j+1)) l h :=
      (pre.map (Q := RunGuardCold.Fresh.Tick w e sig b) fun _ _ _ _ _ s => Or.inl s).trans
        (hist.map (Q := RunGuardCold.Fresh.Tick w e sig b) fun _ _ _ _ _ s => Or.inr (Or.inl s))
    have hm : restricted w h.cpu.external :=
      ticks.fold (fun _ z => restricted w z.cpu.external) p.restricted fun _ _ _ _ prev _ hit =>
        prev.frame ((hit.park hw).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
    have fj : Frame FilterBytes (traceWith e sig b j).cpu.external h.cpu.external :=
      (ent.frame.mono VisitMkdir.filterInput).trans fd
    obtain ⟨count,_,run⟩ := body pre ent hist fresh hd mt (allowedEntry src ent fresh hd mt cap)
      rd kc hm
    exact ⟨count,(run.map (Q := VisitMkdir.VisitTick B w e sig) fun _ _ _ _ _ s => .inr s).weaken
      fun out =>
        ⟨out.1.elim (fun en => .inl (finishAt src call pre ent hist rd kp dk fresh hd mt en))
          (fun en => .inr (finishAtCwd src call pre ent hist rd kp dk fresh hd mt en)),
          out.2.1,fj.trans out.2.2⟩⟩)
  refine ⟨c0+(162+((9+depth)+2))+m+14,by omega,path.history.bind ?_⟩
  rintro l c ⟨_,long,rp,nb,fc⟩
  rcases rp with rp | rp
  · apply ((RunGuardCold.Fresh.VisitMkdir.answerLeafF he p src chk call rp long nb).map
      (Q := VisitMkdir.VisitTick B w e sig) fun _ _ _ _ _ s => .inl (.inr (NetRun.DenialVisit.RowLeaf.fixed (P := HistKeptF) s))).weaken
    rintro _ d ⟨pick,res,keep,priv,fr⟩
    exact ⟨⟨⟨_,pick.ready (by omega) res⟩,priv,keep.mono fun _ hp => hp.1⟩,
      (ProcessRun.field_load d i (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec pick.post.runnable),fc.trans fr⟩
  · apply ((RunGuardCold.Fresh.VisitChdir.answerLeafFCwd he p src chk call rp long nb).map
      (Q := VisitMkdir.VisitTick B w e sig) fun _ _ _ _ _ s => .inl (.inr (NetRun.DenialVisit.RowLeaf.fixed (P := HistKeptF) s))).weaken
    rintro _ d ⟨pick,res,keep,priv,fr⟩
    exact ⟨⟨⟨_,pick.ready (by omega) res⟩,priv,keep⟩,
      (ProcessRun.field_load d i (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec pick.post.runnable),fc.trans fr⟩

end Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitChdir
