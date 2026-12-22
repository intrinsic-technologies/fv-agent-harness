import Kernel.Proofs.ProcessSetupVectorReply
import Kernel.Proofs.ProcessSwitchPoll
import Kernel.Proofs.ProcessSwitchWaitRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup.Vector
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold RunGuardCold.Fresh
open SlotModel.SysTransition (IssuedCall)
open SlotModel.Schedule (ParkedBytes HeldBytes)
open NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open ProcessSwitch (byUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k j l n : Nat} {ip : Addr}

theorem physical (src : ServiceAt w e sig b k j l) :
    PhysicalEntry VisitInvariant w e sig b j 0 :=
  (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
    src.entry).backedVisit.forgetBacking

omit [Kernel.Proofs.NetworkConfig] in
theorem readBytes (p : Addr) (hp : ProcessFiles.InitialBytes p) :
    SlotModel.VectorIO.Untouched 0x123fda0 p := by
  have h := hp.1
  have u := hp.2.1
  exact ⟨FsRun.Records.input ⟨by omega,by omega⟩,
    .inl (show p.toNat + 96 < 0x123fda0 by omega),by omega,
    fun win => by unfold Window at win; omega,.inr h⟩

theorem readv (src : ServiceAt w e sig b k j l) (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 2) : ServiceCut w e sig b j l := by
  have entry := physical src
  obtain ⟨c0,front⟩ := VisitRead.entryPlan entry call (cost := 183)
    fun o => VectorVisit.routedReadv o nr
  obtain ⟨m,plan⟩ := Cost.bindVariable front.history
    (S := fun t c => Replied w e sig b j 0 ip t c ∧ ProcessFiles.Initial c.cpu.external) (by
      rintro u h ⟨span,_,req,hm,_,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
      rw [nr] at hd
      have hd2 : SlotModel.SysTransition.Handler y 2 0x200cae x := hd
      obtain ⟨ready,seg,caller,env,fs,pool,_,code⟩ :=
        readvFreshEntry call entry.src pre ent hist rd kc fresh hd2 mt
      obtain ⟨nb,_,path⟩ := SlotModel.VectorIO.readvTrapPlanS0 (C := (0 : Fin 16) ≠ 0)
        (sig := sig) (j := u) call.env caller env id ready seg fs pool code
      have actual := VisitRead.bodyPlan0 entry call (by rw [nr]; decide) span req hm pre ent hist rd kp fresh hd2 mt
        path SlotModel.SysTransition.slotStores_dma
        (SlotModel.SysTransition.slotStores_nic entry.here.boot.1)
      refine ⟨nb,actual.weaken ?_⟩
      rintro _ c ⟨body,secure,mx,res,kc2⟩
      have init := src.initial.metadata ((dispatchTables ent fresh hd2 mt).mono fun _ hp => .inl hp)
      exact ⟨finishAt entry.src call pre ent hist rd kp dk fresh hd2 mt
        (readvEndAt kc body secure mx res kc2),
        init.frame ((SlotModel.VectorIO.readvKeptFrame res).mono readBytes)⟩)
  exact serviceReply src call (by rw [nr]; unfold Assembly.Slice.RetryNumber; decide)
    (cost := c0+183+m) (by omega) plan

theorem poll (src : ServiceAt w e sig b k j l) (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 30) : ServiceCut w e sig b j l := by
  have entry := physical src
  obtain ⟨_,front⟩ := VisitRead.entryPlan entry call (cost := 183) fun o => VisitPoll.routedPoll o nr
  obtain ⟨u,h,ju,ul,span,_,req,hm,_,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    byUser front (fun s => s.priv) rfl entry.here.covered src.lt src.user.1
  have cut := entry.cut span
  obtain ⟨dev,reg⟩ := VisitRead.handlerDevice entry call pre ent hist fresh hd mt
  rw [nr] at req hd
  have start := VisitPoll.prepare entry.src call cut hm pre ent hist rd kc kp fresh hd mt
  obtain ⟨_,plan⟩ := VisitPoll.serviceBody (sig := sig) (l := u) b call.env cut.boot.1 start
  have actual := VisitPoll.physicalBody entry.src cut dev reg start.trap req plan
    (fun hit => hit) (fun ne => (ne rfl).elim)
  obtain ⟨t,c,ut,tl,sp,atC,ticks,stage⟩ := byUser actual (fun s => s.priv) cut.actual
    cut.covered ul src.user.1
  have rp := VisitPoll.replyOf entry.src call pre ent hist rd kc kp dk fresh hd mt ticks stage
  have stack : SlotModel.Borrow.Poll.Stack 0x123ff18 := ⟨by decide,by decide⟩
  have kept := (freshEnd rd.world kc (ticks.map fun _ _ _ _ _ hit => hit.drop) stage).2
  have tables := (dispatchTables ent fresh hd mt).trans
    (kept.mono fun _ hp => SlotModel.Borrow.Poll.retryPollKept_tables stack hp)
  have init := src.initial.metadata (tables.mono fun _ hp => .inl hp)
  obtain ⟨_,_,_,startEnt,_,_,keep,_⟩ := rp.route
  have fr : Frame (FreshKeepW 0) (traceWith e sig b j).cpu.external c.cpu.external :=
    (startEnt.frame.mono fun _ hp => hp.1.1).trans keep
  have peer : Frame (ParkedBytes 1) (traceWith e sig b j).cpu.external c.cpu.external :=
    (FreshKeepW.held fr (by decide : (1 : Fin 16) ≠ 0)).mono fun _ hp => HeldBytes.ofParked hp
  have long : j+1+1 ≤ t := by omega
  by_cases block : (view c).regs[0] = KernelObjects.Dispatch.kBlock
  · have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
    have ready := rp.blocked entry.here entry.src chk call (cost := 1) (by decide) long
      (by rw [nr]; unfold Assembly.Slice.RetryNumber; decide) block
    exact blocked ready init peer (by omega) tl src.user.1
  have ans := VisitWrite.replyPlan (sig := sig) (l := t) call.env rp.reply rp.top rp.state
    block rp.ready rp.kernel
  obtain ⟨m,d,tm,ml,_,_,out⟩ := byUser ans (fun s => s.1.1.kernel.priv.1) atC
    (sp.traced cut.actual cut.covered).1 tl src.user.1
  obtain ⟨⟨r,ready⟩,_⟩ := VisitPoll.answerStop entry call nr rp (cost := 1) (by decide) long out
  obtain ⟨_,_,_,_,_,_,z,_,ram,matchD⟩ := out
  have after := FreshKeep.held (VisitWrite.replyKeep ram matchD) (by decide : (1 : Fin 16) ≠ 0)
  exact ⟨m,d,by omega,ml,init.metadata ((replyTables ram matchD).mono fun _ hp => .inl hp),
    peer.trans (after.mono fun _ hp => HeldBytes.ofParked hp),.inl ⟨r,ready⟩⟩

theorem toolsLive (src : ServiceAt w e sig b k j l) :
    Transport.live ProcessRun.lm (traceWith e sig b j) 1 := by
  have roles : Frame ProcessRun.RoleBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b j).cpu.external := by
    apply src.records.mono
    rintro p ⟨i,h⟩
    unfold Window at h
    have := i.isLt
    unfold FsRun.Records
    omega
  have first := src.topology.2.2.1 1
  rw [ite_eq_left (by decide)] at first
  exact .inl ((ProcessRun.role_eq roles 1 (off := 688) (by decide) (by decide)).trans first.2)

theorem wait4 (src : ServiceAt w e sig b k j l) (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 24) : ServiceCut w e sig b j l := by
  have entry := physical src
  obtain ⟨_,front⟩ := VisitRead.entryPlan entry call (cost := 185) fun o => VisitWait.routedWait4 o nr
  obtain ⟨u,h,ju,ul,span,_,req,hm,_,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    byUser front (fun s => s.priv) rfl entry.here.covered src.lt src.user.1
  rw [nr] at hd
  have hd24 : SlotModel.SysTransition.Handler y 24 0x200cae x := hd
  have atH := VisitWait.handler entry call pre ent hist rd kc kp fresh hd24 mt
  have cut := entry.cut span
  obtain ⟨_,_,plan⟩ := atH.body entry cut ent kp hm req
  obtain ⟨t,c,ut,tl,sp,_,⟨_,path⟩,_,post⟩ :=
    byUser plan (fun s => s.priv) cut.actual cut.covered ul src.user.1
  have stop := entry.cut (span.trans sp)
  have copy := VisitWait.atReply entry call nr pre ent hist rd kc kp dk fresh hd24 mt
    atH cut stop path (by omega) post
  obtain ⟨stored,stride⟩ := ProcessSwitch.waitStored call ent fresh hd24 mt post.1.2
  have peer : Frame (ParkedBytes 1) (traceWith e sig b j).cpu.external c.cpu.external :=
    (stored.peer 1 (by decide) (toolsLive src)).mono fun _ hp => .inr hp
  obtain ⟨_,_,_,_,_,_,_,⟨z,done,sh⟩,_,stable⟩ := post.1.2
  have body : Frame (SlotModel.SysTransition.Kept0 0x123ff18 h.cpu.external)
      h.cpu.external c.cpu.external :=
    SlotModel.SysTransition.waitActual rd.world (.inl rfl) done sh stable
  have tables := (dispatchTables ent fresh hd24 mt).trans
    (body.mono fun _ hp => SlotModel.SysTransition.kept_tables (.inl rfl) hp)
  have init := src.initial.metadata (tables.mono fun _ hp => .inl hp)
  rcases copy.2 with ⟨ready,_⟩ | ⟨_,_,ans⟩
  · exact blocked ready init peer (by omega) tl src.user.1
  obtain ⟨v,_,env,rep,top,run,ok,ready,kernel,out⟩ := ans
  have same := VisitWait.stride_injective (rep.stride.symm.trans stride)
  subst v
  have ans := VisitWrite.replyPlan (sig := sig) (l := t) env rep top run ok ready kernel
  obtain ⟨m,d,tm,ml,_,_,last⟩ := byUser ans (fun s => s.1.1.kernel.priv.1) stop.actual
    stop.covered tl src.user.1
  obtain ⟨⟨r,ready⟩,_⟩ := out last
  obtain ⟨_,_,_,_,_,_,_,_,ram,matchD⟩ := last
  have after := FreshKeep.held (VisitWrite.replyKeep ram matchD) (by decide : (1 : Fin 16) ≠ 0)
  exact ⟨m,d,by omega,ml,init.metadata ((replyTables ram matchD).mono fun _ hp => .inl hp),
    peer.trans (after.mono fun _ hp => HeldBytes.ofParked hp),.inl ⟨r,ready⟩⟩

end Kernel.Proofs.Direct.ProcessSetup.Vector
