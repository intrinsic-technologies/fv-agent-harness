import Kernel.Proofs.AssemblySliceLayout

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootLayout
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open KeyHandoff Registry RunGuardCold
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {b x y z d a c : PlatformState} {i j l k t u n : Nat}

abbrev Retained (b x : PlatformState) := Frame Region b.cpu.external x.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem throughNic (hw : valid w) (f : Retained b x)
    (h : Frame (nicFixed w) x.cpu.external y.cpu.external) : Retained b y :=
  f.trans (h.mono fun _ hp => nic hp hw)

theorem resetFrame (hb : Booted pin w e b) (h : ResetAt w e sig b i x) :
    Retained b x := by
  obtain ⟨p,q,v,_,a,ret,out,post,_⟩ := h.post.1
  have kept : Retained b (traceWith e sig b p) := by
    apply ret.paging.1.2.2.2.data.mono
    intro r hr
    unfold Region Window at hr
    exact ⟨.inl (by unfold inData; omega),by unfold Window; omega⟩
  have ram : Retained b v := by
    refine kept.trans (ret.out.frame.mono ?_)
    intro r hr
    refine ⟨regionInput hr,?_⟩
    unfold Region Window at hr
    unfold Ramfs.intact Allocation.Region Window
    omega
  exact throughNic hb.1 ram (out.boot.read.frame.trans post.frame)

theorem reported (hb : Booted pin w e b) (out : AdminReported w e sig b i x up j y)
    (keep : Retained b x) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) :
    Retained b (traceWith e sig b n) := by
  obtain ⟨_,_,_,_,ret,_,_,exit⟩ := out.caller
  have pos := exit.done.pos
  have le : j ≤ n := Nat.le_of_not_gt fun lt => pos.prior n lt first.1
  have plan := Assembly.Slice.installReported hb exit (ret.start hb).bp out.strings
    out.before out.tables out.mac out.hist out.device out.cpu out.stage
  obtain ⟨l,c,path,_,done⟩ := before_user plan.toPrefix pos.atIndex pos.covered
    (fun step => step.kernel) le first.1
  obtain rfl := (done.pairedEntry hb).first.unique first
  obtain rfl := (path.traced pos.atIndex pos.covered).2.1
  refine keep.trans (Frame.trans (exit.done.frame.mono ?_) (install hb.1 exit.ready.precise done))
  intro r hr
  refine ⟨⟨(nic hr hb.1).1,?_⟩,?_⟩
  · unfold Region Window at hr
    unfold Console.Report.Protected Window
    omega
  · change ¬ (0xea600000 ≤ r.toNat ∧ r.toNat < 0xea601000)
    unfold Region Window at hr
    omega

theorem offline (hb : Booted pin w e b) (out : OfflineReturn w e sig b i x j y)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Retained b (traceWith e sig b n) := by
  obtain ⟨_,_,_,_,_,_,_,exit⟩ := out.caller
  obtain ⟨mac,hist,_⟩ := reportMac hb out
  have cur := out.reset.post.2.2.2.2.1
  have init := DmaRun.unused_reset (DmaRun.scheduled_boot hb out.reset.early)
    (cur.beforeTx hb) out.device
  have dev := (DmaRun.BootDevice.offline init).report hb exit.done
  have cpu := out.path.fold (fun _ v => WipeCpu b.cpu v.cpu) (resetCpu hb out.reset)
    (fun _ _ _ _ prev _ step => prev.trans (LoaderBoundary.reportCpu step.1))
  have res : AdminReported w e sig b i x false j y :=
    ⟨out.caller,out.path,out.strings.ready out.reset.post.strings,out.before,out.tables,
      mac,hist,dev,cpu,offlineStage hb out⟩
  exact reported hb res (resetFrame hb out.reset) first

theorem atReport (hb : Booted pin w e b) (h : Assembly.Slice.AtAdminReport w e sig b i x)
    (keep : Retained b x) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) :
    Retained b (traceWith e sig b n) := by
  obtain ⟨_,entry,cpu,stage⟩ := h
  obtain ⟨_,_,_,_,_,_,_,pre,_⟩ := entry.caller
  have pos := pre.serial.pos
  have le : i ≤ n := Nat.le_of_not_gt fun lt => pos.prior n lt first.1
  obtain ⟨_,_,_,_,out⟩ := before_user (entry.run hb cpu stage).toPrefix
    pos.atIndex pos.covered (fun step => step.kernel) le first.1
  exact reported hb out keep first

theorem shutdown (hb : Booted pin w e b) (h : AdminCaller w e sig b i x)
    (pre : AdminPrefix w e sig b i x) (cur : RunMac.Cursor w e sig b i x)
    (mac : NicAdmin.Mac.Recovering x)
    (pc : x.cpu.RIP = 0x208ed0) (sp : x.cpu.GPR[4] = 0x123fe90)
    (bound : (X86Proofs.memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11)
    (keep : Retained b x)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Retained b (traceWith e sig b n) := by
  obtain ⟨p,q,m,r,ret,lo,hi,report,saved⟩ := h.caller
  have pos := report.serial.pos
  have le : i ≤ n := Nat.le_of_not_gt fun lt => pos.prior n lt first.1
  have plan := NicExec.reportOfflineTrace hb.2.1 hb (cur.beforeTx hb) h.ready
    pc sp h.off report.session.nonzero saved bound
  obtain ⟨j,y,path,_,str,out,dev,log⟩ := KeyHandoff.before_user plan.toPrefix pos.atIndex pos.covered
    (fun step => (Assembly.Tick.nicShutdown (b := b) step.1).kernel) le first.1
  obtain ⟨_,_,_,_,clear,write,rest⟩ := log
  have post := pre.shutdown hb path
  have raw := path.map (Q := NicExec.ShutdownStep w e sig) fun _ _ _ _ _ s => s.1
  have cursor := NicExec.shutdownCursor cur out.live raw
    (mac.beforeReset h.ready.dma clear write rest)
  have back := raw.fold (fun _ v => FlowCert.DmaBacked v.cpu.external) h.ready.dmaBacked
    (fun _ _ _ _ old edge step => step.dmaBacked edge old)
  have after := report.through (raw.map fun _ _ _ _ edge s => s.beforeConsole edge)
    out.live out.frame
  have entry : AdminReport w e sig b j y false :=
    ⟨⟨p,q,m,r,ret,lo,hi,after,x,_,out⟩,h.files.nic hb.1 out.frame,back,str.ready h.strings,
      post.before,h.tables.trans (out.frame.mono fun _ => Gdt.fixed hb.1),
      NicAdmin.Mac.Continuing.offline cursor dev,cursor.fresh.hist,
      DmaRun.BootDevice.reset hb post.ticks out dev⟩
  exact atReport (i := j) (x := y) hb ⟨false,entry,post.cpu,post.stage⟩
    (keep.trans (out.frame.mono fun _ hp => nic hp hb.1)) first

theorem down (hb : Booted pin w e b) (h : HostDown w e sig b x l d t c)
    (tail : X86Proofs.memLoad d.cpu.external 0x62a9e0 16 = 1)
    (keep : Retained b d)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Retained b (traceWith e sig b n) := by
  have count : Inside Workspace 0x62a9e0 2 := by direct_guard []
  have now := (h.exit.frame.load (n := 16)
    (count.mono fun _ hp => Inputs.stable hb.1 (.inl hp))).trans tail
  exact shutdown hb h.caller h.toAdminPrefix h.cur h.mac h.exit.pc h.exit.sp
    (by rw [now]; decide)
    (keep.trans (h.exit.frame.mono fun _ hp => (nic hp hb.1).1)) first

theorem rejected (hb : Booted pin w e b) (attrs : AttrReply w e sig b x l d u a)
    (bad : AttrRejected w e sig b x u a k c)
    (keep : Retained b a)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Retained b (traceWith e sig b n) := by
  obtain ⟨_,_,_,_,_,_,_,report,_⟩ := bad.caller.caller
  have pos := report.serial.pos
  have le : k ≤ n := Nat.le_of_not_gt fun lt => pos.prior n lt first.1
  obtain ⟨_,_,_,_,caller,pre,cur,mac,pc,sp,bound,f⟩ := KeyHandoff.before_user
    (RoleLoader.Budget.rejectionPlan hb attrs bad).toPrefix pos.atIndex pos.covered
    (fun step => (Assembly.Tick.nicGuarded (b := b) step.1).kernel) le first.1
  have saved := keep.trans (bad.frame.mono fun _ hp => (nic hp hb.1).1)
  exact shutdown hb caller pre cur mac pc sp bound
    (saved.trans (f.mono fun _ hp => nic hp hb.1)) first

theorem fromQueue (hb : Booted pin w e b)
    (keep : Retained b d)
    (pos : traceWith e sig b j = x) (cov : CoveredPrefix e sig b j) (le : j ≤ n)
    (plan : Resume.Plan e sig (Assembly.Tick w e sig b) j x (fun l y =>
      Assembly.Slice.AtAdminReport w e sig b l y ∧
      Frame (Registry.nicFixed w) d.cpu.external y.cpu.external))
    (user : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Retained b (traceWith e sig b n) := by
  obtain ⟨_,_,_,_,report,finalFrame⟩ := KeyHandoff.before_user plan.toPrefix pos cov
    (fun step => step.kernel) le user.1
  exact atReport hb report (throughNic hb.1 keep finalFrame) user

theorem armed (hb : Booted pin w e b) (h : HostArmed w e sig b i x j z)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) (le : j ≤ n) :
    Retained b (traceWith e sig b n) := by
  obtain ⟨cov,atJ,_⟩ := h.toHostPoll.ticks.traced (b₀ := b) rfl covered_zero
  obtain ⟨u,a,path,lo,l,d,reply,branch⟩ := before_user
    (RoleLoader.Budget.commands hb h).toPrefix atJ cov
    (fun step => (Assembly.Tick.nicRead (b := b) step.1).kernel) le first.1
  have after : Retained b d := throughNic hb.1 (resetFrame hb h.reset) (reply.retained hb).2
  rcases branch with ⟨_,failure⟩ | ⟨_,attrs⟩
  · exact down hb failure reply.tail after first
  obtain ⟨covU,atU,_⟩ := path.traced atJ cov
  obtain ⟨k,c,_,late,res⟩ := before_user (attrs.adoption hb).toPrefix
    atU covU (fun step => (Assembly.Tick.nicQuiet (b := b) step.1).kernel) lo first.1
  have initial : Retained b a := throughNic hb.1 after (attrs.retained hb).2
  rcases res with bad | good
  · exact rejected hb attrs bad initial first
  obtain ⟨_,_,_,_,ret,low,high,pre,tables,call⟩ := RoleLoader.Budget.start hb reply attrs good
  have keep : Retained b c := throughNic hb.1 initial good.fixed
  obtain ⟨covered,atK,_⟩ := pre.ticks.traced (b₀ := b) rfl covered_zero
  obtain ⟨v,s,span,bound,out⟩ := before_user (call.commandsFixed hb pre tables).toPrefix
    atK covered (fun step => (Assembly.Tick.nicRead (b := b) step.1).kernel) late first.1
  obtain ⟨covV,atV,_⟩ := span.traced atK covered
  rcases out with ⟨failed,fr,_⟩ | ⟨_,y,_,cursor,post,steps,bp,fr⟩
  · exact fromQueue (d := s) hb (throughNic hb.1 keep fr) atV covV bound
      (failedFixed hb ret low high failed) first
  · exact fromQueue (d := y) hb (throughNic hb.1 keep fr) atV covV bound
      (reportAfterRssFixed hb ret low high cursor post steps bp) first

theorem firstFrame (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) :
    Retained b (traceWith e sig b n) := by
  obtain ⟨_,_,_,lo,reset⟩ := before_user (b := b) (BootPair.resetPlan hb sig).toPrefix
    rfl covered_zero (fun step => step.kernel) (Nat.zero_le n) first.1
  rcases reset.cases with ⟨_,_,go⟩ | ⟨_,_,_,_,_,_,_,_,_,_,report,_⟩
  · obtain ⟨_,_,_,le,h⟩ := before_user (reset.armedTick hb go).toPrefix
      reset.state reset.covered (fun step => step.kernel) lo first.1
    exact armed hb h first le
  · obtain ⟨_,_,_,_,done⟩ := before_user (reset.offline hb report.pc).toPrefix
      reset.state reset.covered (fun step => step.kernel) lo first.1
    exact offline hb done first

theorem words (hb : Booted pin w e b) (f : Retained b x) :
    UserMap.LayoutWords x.cpu.external ∧ WordAt x.cpu.external 0x20d010 0x1a00000 := by
  refine ⟨(UserMap.LayoutWords.boot hb).frame (f.mono ?_),
    (Paging.LayoutWords.boot hb).root.frame f ?_⟩
  · intro p hp
    unfold UserMap.layoutArea Window at hp
    unfold Region Window
    omega
  · intro u hu
    unfold Region Window
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega

theorem firstWords (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) :
    let ram := (traceWith e sig b n).cpu.external
    UserMap.LayoutWords ram ∧ WordAt ram 0x20d010 0x1a00000 :=
  words hb (firstFrame hb first)

end Kernel.Proofs.Direct.BootLayout
