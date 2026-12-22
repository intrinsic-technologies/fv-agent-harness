import Kernel.Proofs.NicAdminMacCommands

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a c z d : PlatformState} {i j k l n : Nat}

open RunGuardCold BootPair Registry
open scoped X86.Machine.Hardware
variable {u : Nat}

theorem recoveryReport (hb : Booted pin w e b) (stop : Resume.Ceases sig n)
    (h : AdminCaller w e sig b i x) (pre : AdminPrefix w e sig b i x)
    (cur : RunMac.Cursor w e sig b i x) (mac : Recovering x)
    (pc : x.cpu.RIP = 0x208ed0) (sp : x.cpu.GPR[4] = 0x123fe90)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) : LoggedReport w e sig b := by
  obtain ⟨p,q,a,k,ret,lo,hi,report,saved⟩ := h.caller
  have plan := NicExec.reportOfflineTrace hb.2.1 hb (cur.beforeTx hb) h.ready
    pc sp h.off report.session.nonzero saved bound
  obtain ⟨j,y,path,_,str,out,dev,log⟩ := plan.run stop
  obtain ⟨_,_,_,_,clear,write,rest⟩ := log
  have final := pre.shutdown hb path
  have raw := path.map (Q := NicExec.ShutdownStep w e sig) fun _ _ _ _ _ step => step.1
  have silent := mac.beforeReset h.ready.dma clear write rest
  have cursor := NicExec.shutdownCursor cur out.live raw silent
  have back := raw.fold (fun _ v => FlowCert.DmaBacked v.cpu.external) h.ready.dmaBacked
    (fun _ _ _ _ old edge step => step.dmaBacked edge old)
  have after := report.through (raw.map fun _ _ _ _ edge step => step.beforeConsole edge)
    out.live out.frame
  exact ⟨j,y,⟨false,⟨⟨p,q,a,k,ret,lo,hi,after,x,_,out⟩,h.files.nic hb.1 out.frame,back,
    str.ready h.strings,final.before,h.tables.trans (out.frame.mono fun _ => Gdt.fixed hb.1),
    Continuing.offline cursor dev,cursor.fresh.hist,DmaRun.BootDevice.reset hb final.ticks out dev⟩,
    final.cpu,final.stage⟩,cursor.fresh.checked⟩

theorem rejectedReport (hb : Booted pin w e b) (stop : Resume.Ceases sig n)
    (pre : AdminPrefix w e sig b u a) (bad : AttrRejected w e sig b x u a i c) :
    LoggedReport w e sig b := by
  have early := pre.read hb (bad.path.map (Q := PC.protect (ReadCheck w e sig))
    fun _ _ _ _ _ step => ⟨.inl step.1,step.2⟩)
  have exit := NicExec.AttrReturn.epilogue (sig := sig) (i := i)
    hb.2.1 bad.caller.ready bad.pc bad.sp bad.saved
  have result : c.cpu.GPR[14].setWidth 32 = 0 :=
    (congrArg (fun v : BitVec 64 => v.setWidth 32) bad.zero).trans rfl
  rw [result] at exit
  have down := exit.bind (m := 2) fun {_ _} out => out.down hb.2.1
  obtain ⟨j,y,_,_,out⟩ := down.plan.run stop
  obtain ⟨recov,cursor,_⟩ := out.silent bad.recovering bad.caller.ready.dma bad.watch.cursor
  have path := out.path.map (Q := PC.protect (ReadCheck w e sig))
    fun _ _ _ _ _ step => ⟨.inl step.1,step.2⟩
  have fixed : Frame (AdminFixed w) c.cpu.external y.cpu.external :=
    out.frame.mono fun _ hp => (hp.bounds hb.1).1.1
  have caller := bad.caller.read path out.ready out.fields fixed
  have count : Inside Workspace 0x62a9e0 2 := by direct_guard []
  have now := (out.frame.load (n := 16)
    (count.mono fun _ hp => Inputs.stable hb.1 (.inl hp))).trans bad.tail
  exact recoveryReport hb stop caller (early.read hb path) cursor recov out.pc out.sp
    (by rw [now]; decide)

theorem CommandJournal.accepted (journals : CommandJournal) (hb : Booted pin w e b)
    (stop : Resume.Ceases sig n) (reply : HostReply w e sig b i x j z l d)
    (attrs : AttrReply w e sig b x l d u a) (good : AttrAdopted w e sig b x u a k c) :
    LoggedReport w e sig b := by
  have pre := attrs.toAdminPrefix.quiet hb good.path
  obtain ⟨tables,p,q,m,t,ret,lo,hi,report,saved⟩ :=
    attrs.caller.afterMac good.path good.ready good.fixed good.stack
  have caller : NicExec.Queue.AtCaller w e sig b t m.cpu.GPR 2 k c :=
    ⟨good.ready,report,attrs.caller.files.nic hb.1 good.fixed,attrs.caller.ramfs.nic hb.1 good.fixed,
      pre.before,good.strings.ready attrs.caller.strings,good.tx,good.mac,good.prior,good.clear,
      good.events attrs.ring,good.admin,good.aenq,good.tail,good.off,saved,good.counters⟩
  have start : NicExec.Admin.Start w e sig b t m.cpu.GPR x.cpu.GPR k c :=
    ⟨caller,good.flag,good.marks,good.pc,good.sp,good.bp,good.saved,reply.bp,good.r12,reply.base,
      good.equal,report.session.nonzero,good.idle.early,
      by rw [good.dev]; exact attrs.produced,
      by rw [good.dev]; exact attrs.watch.active,
      by rw [good.dev]; exact attrs.watch.ready,
      by rw [good.dev]; exact attrs.enabled,
      good.head,good.clean⟩
  exact journals.report hb ret lo hi start pre tables good.checks stop

theorem CommandJournal.armed (journals : CommandJournal) (hb : Booted pin w e b)
    (stop : Resume.Ceases sig n) (armed : HostArmed w e sig b i x j z) :
    LoggedReport w e sig b := by
  obtain ⟨u,a,_,_,l,d,reply,branch⟩ := (armed.commands hb).run stop
  rcases branch with ⟨_,down⟩ | ⟨_,attrs⟩
  · have count : Inside Workspace 0x62a9e0 2 := by direct_guard []
    have now := (down.exit.frame.load (n := 16)
      (count.mono fun _ hp => Inputs.stable hb.1 (.inl hp))).trans reply.tail
    exact recoveryReport hb stop down.caller down.toAdminPrefix down.cur down.mac
      down.exit.pc down.exit.sp (by rw [now]; decide)
  obtain ⟨k,c,_,_,bad | good⟩ := (attrs.adoption hb).run stop
  · exact rejectedReport hb stop attrs.toAdminPrefix bad
  · exact journals.accepted hb stop reply attrs good

end Kernel.Proofs.Direct.NicAdmin.Mac
