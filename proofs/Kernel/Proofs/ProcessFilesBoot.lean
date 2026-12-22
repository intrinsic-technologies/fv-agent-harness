import Kernel.Proofs.ProcessFilesLoader
import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.RoleLoaderBudget

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Registry RunGuardCold KeyHandoff
open RoleLoader.Budget (commands rejectionPlan start)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {b x y z d a c : PlatformState} {i j k l n t u : Nat}

theorem offline (hb : Booted pin w e b) (out : OfflineReturn w e sig b i x j y)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) :
    Initial (traceWith e sig b n).cpu.external := by
  obtain ⟨_,_,_,_,_,_,_,exit⟩ := out.caller
  obtain ⟨mac,hist,_⟩ := reportMac hb out
  have cur := out.reset.post.2.2.2.2.1
  have init := DmaRun.unused_reset (DmaRun.scheduled_boot hb out.reset.early)
    (cur.beforeTx hb) out.device
  have dev := (DmaRun.BootDevice.offline init).report hb exit.done
  have cpu := out.path.fold (fun _ v => WipeCpu b.cpu v.cpu) (resetCpu hb out.reset)
    (fun _ _ _ _ prev _ step => prev.trans (LoaderBoundary.reportCpu step.1))
  exact readyAtFirst hb (i := i) (x := x) (up := false)
    ⟨out.caller,out.path,out.strings.ready out.reset.post.strings,out.before,out.tables,
      mac,hist,dev,cpu,offlineStage hb out⟩ out.reset.post.2.1 first

theorem atReport (hb : Booted pin w e b) (h : Assembly.Slice.AtAdminReport w e sig b i x)
    (ready : Ramfs.Ready w x.cpu.external)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Initial (traceWith e sig b n).cpu.external := by
  obtain ⟨_,entry,cpu,stage⟩ := h
  obtain ⟨_,_,_,_,_,_,_,pre,_⟩ := entry.caller
  have pos := pre.serial.pos
  have le : i ≤ n := Nat.le_of_not_gt fun lt => pos.prior n lt first.1
  obtain ⟨_,_,_,_,out⟩ := before_user (entry.run hb cpu stage).toPrefix
    pos.atIndex pos.covered (fun step => step.kernel) le first.1
  exact readyAtFirst hb out ready first

theorem shutdown (hb : Booted pin w e b) (h : AdminCaller w e sig b i x)
    (pre : AdminPrefix w e sig b i x) (cur : RunMac.Cursor w e sig b i x)
    (mac : NicAdmin.Mac.Recovering x)
    (pc : x.cpu.RIP = 0x208ed0) (sp : x.cpu.GPR[4] = 0x123fe90)
    (bound : (X86Proofs.memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Initial (traceWith e sig b n).cpu.external := by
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
    (h.ramfs.nic hb.1 out.frame) first

theorem down (hb : Booted pin w e b) (h : HostDown w e sig b x l d t c)
    (tail : X86Proofs.memLoad d.cpu.external 0x62a9e0 16 = 1)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Initial (traceWith e sig b n).cpu.external := by
  have count : Inside Workspace 0x62a9e0 2 := by direct_guard []
  have now := (h.exit.frame.load (n := 16)
    (count.mono fun _ hp => Inputs.stable hb.1 (.inl hp))).trans tail
  exact shutdown hb h.caller h.toAdminPrefix h.cur h.mac h.exit.pc h.exit.sp
    (by rw [now]; decide)
    first

theorem rejected (hb : Booted pin w e b) (attrs : AttrReply w e sig b x l d u a)
    (bad : AttrRejected w e sig b x u a k c)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Initial (traceWith e sig b n).cpu.external := by
  obtain ⟨_,_,_,_,_,_,_,report,_⟩ := bad.caller.caller
  have pos := report.serial.pos
  have le : k ≤ n := Nat.le_of_not_gt fun lt => pos.prior n lt first.1
  obtain ⟨_,_,_,_,caller,pre,cur,mac,pc,sp,bound,_⟩ := KeyHandoff.before_user
    (rejectionPlan hb attrs bad).toPrefix pos.atIndex pos.covered
    (fun step => (Assembly.Tick.nicGuarded (b := b) step.1).kernel) le first.1
  exact shutdown hb caller pre cur mac pc sp bound first

theorem fromQueue (hb : Booted pin w e b)
    (ready : Ramfs.Ready w d.cpu.external)
    (pos : traceWith e sig b j = x) (cov : CoveredPrefix e sig b j) (le : j ≤ n)
    (plan : Resume.Plan e sig (Assembly.Tick w e sig b) j x (fun l y =>
      Assembly.Slice.AtAdminReport w e sig b l y ∧
      Frame (Registry.nicFixed w) d.cpu.external y.cpu.external))
    (user : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Initial (traceWith e sig b n).cpu.external := by
  obtain ⟨_,_,_,_,report,keep⟩ := KeyHandoff.before_user plan.toPrefix pos cov
    (fun step => step.kernel) le user.1
  exact atReport hb report (ready.nic hb.1 keep) user

theorem armed (hb : Booted pin w e b) (h : HostArmed w e sig b i x j z)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) (le : j ≤ n) :
    Initial (traceWith e sig b n).cpu.external := by
  obtain ⟨cov,atJ,_⟩ := h.toHostPoll.ticks.traced (b₀ := b) rfl covered_zero
  obtain ⟨u,a,path,lo,l,d,reply,branch⟩ := KeyHandoff.before_user
    (commands hb h).toPrefix atJ cov (fun step => (Assembly.Tick.nicRead (b := b) step.1).kernel)
    le first.1
  rcases branch with ⟨_,failure⟩ | ⟨_,attrs⟩
  · exact down hb failure reply.tail first
  obtain ⟨covU,atU,_⟩ := path.traced atJ cov
  obtain ⟨k,c,_,late,res⟩ := KeyHandoff.before_user (attrs.adoption hb).toPrefix
    atU covU (fun step => (Assembly.Tick.nicQuiet (b := b) step.1).kernel) lo first.1
  rcases res with bad | good
  · exact rejected hb attrs bad first
  obtain ⟨p,q,m,t,ret,low,high,pre,tables,call⟩ := start hb reply attrs good
  obtain ⟨cov,atK,_⟩ := pre.ticks.traced (b₀ := b) rfl covered_zero
  have plan := call.commandsFixed hb pre tables
  obtain ⟨j,x,path,bound,out⟩ := KeyHandoff.before_user plan.toPrefix atK cov
    (fun step => (Assembly.Tick.nicRead (b := b) step.1).kernel) late first.1
  obtain ⟨covered,state,_⟩ := path.traced atK cov
  rcases out with ⟨failed,fr,_⟩ | ⟨_,y,_,cursor,post,steps,bp,fr⟩
  · have kept := call.caller.ramfs.nic hb.1 fr
    exact fromQueue (d := x) hb kept state covered bound (failedFixed hb ret low high failed) first
  · have kept := call.caller.ramfs.nic hb.1 fr
    exact fromQueue (d := y) hb kept state covered bound
      (reportAfterRssFixed hb ret low high cursor post steps bp) first

theorem checkedFirst (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) :
    Initial (traceWith e sig b n).cpu.external := by
  obtain ⟨i,x,_,lo,reset⟩ := KeyHandoff.before_user (b := b)
    (BootPair.resetPlan hb sig).toPrefix rfl covered_zero (fun step => step.kernel)
    (Nat.zero_le n) first.1
  rcases reset.cases with ⟨_,_,go⟩ | ⟨_,_,_,_,_,_,_,_,_,_,report,_⟩
  · obtain ⟨_,_,_,le,h⟩ := KeyHandoff.before_user (reset.armedTick hb go).toPrefix
      reset.state reset.covered (fun step => step.kernel) lo first.1
    exact armed hb h first le
  · obtain ⟨_,_,_,_,done⟩ := KeyHandoff.before_user (reset.offline hb report.pc).toPrefix
      reset.state reset.covered (fun step => step.kernel) lo first.1
    exact offline hb done first

theorem atFirst (hb : Booted pin w e b)
    (first : FirstUser (Kernel.Spec.Execution.traceWith e sig b) n) :
    Initial (Kernel.Spec.Execution.traceWith e sig b n).cpu.external := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  rw [sim.state first.covered]
  apply checkedFirst hb
  constructor
  · rw [← sim.state first.covered]
    exact first.1
  · intro j lt
    rw [← sim.state (first.covered.mono (Nat.le_of_lt lt))]
    exact first.2 j lt

end Kernel.Proofs.Direct.ProcessFiles
