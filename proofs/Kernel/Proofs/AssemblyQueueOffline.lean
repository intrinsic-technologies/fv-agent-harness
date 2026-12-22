import Kernel.Proofs.ColdGuardPagingNicShutdownPC
import Kernel.Proofs.RunGuardAdminCoverage
import Kernel.Proofs.RunGuardAdminRecovery
import Kernel.Proofs.AssemblyQueueStart
import Kernel.Proofs.AssemblyBootAdmin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions BootPair Registry NetRun
open SlotModel.EgressRun.Filter (Template)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x z : PlatformState} {p l t start i k : Nat} {r : Regs}

theorem failedReportTx (hb : Booted pin w e b) (ret : Ramfs.Returned w e sig b p l a)
    (lo : 62 ≤ t) (hi : t+10+Paging.cost ≤ l)
    (failed : NicExec.Admin.Failed w e sig b t a.cpu.GPR i x)
    (prior : RunIngress.BootCoverage e sig b i) (before : NicExec.BeforePost e sig b i x)
    (poll : DmaRun.PollReady x.nic.cfg x.nic.dev x.cpu.external) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (Assembly.Slice.AtTxReport w e sig b) := by
  have plan := NicExec.reportOfflineBootTrace hb.2.1 hb failed.tx failed.ready failed.pc failed.sp
    failed.off failed.report.session.nonzero failed.saved failed.bound
  have logged := planPairedWith (w := w)
    (H := Span e sig (PC.protect (NicExec.ShutdownStep w e sig)) i x) plan (.zero _ _)
    (fun edge step path => ⟨step.1.modelReplay,path.snoc edge step⟩)
  apply (logged.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ s => Assembly.Tick.nicShutdown s.1.1)).weaken
  rintro j y ⟨⟨str,out,dev,log⟩,path⟩
  have checks := log.bootSpanOfQuiet failed.ready.dma failed.tx.idle
    (fun q => before.noBuffers.coverPoll poll (NicExec.Quiet.acqSpan q before.dma))
  have covered := prior.extend failed.tx.state failed.tx.cover checks
  have final := failed.pre.shutdown hb path
  have raw := path.map (Q := NicExec.ShutdownStep w e sig) fun _ _ _ _ _ s => s.1
  have adopted := (failed.mac.through hb.1 failed.tx.cover failed.tx.state raw
    (fun s => NicBar.LinkRoute.Step.mac (w := w) (sig := sig) (.inl s))).1
  have back := raw.fold (fun _ v => FlowCert.DmaBacked v.cpu.external) failed.ready.dmaBacked
    (fun _ _ _ _ old edge step => step.dmaBacked edge old)
  have after := failed.report.through (raw.map fun _ _ _ _ edge s => s.beforeConsole edge)
    out.live out.frame
  exact ⟨false,⟨⟨p,l,a,t,ret,lo,hi,after,x,_,out⟩,failed.files.nic hb.1 out.frame,back,
    str.ready failed.strings,final.before,failed.tables.trans (out.frame.mono fun _ => Gdt.fixed hb.1),
    .adopted adopted,adopted.history,DmaRun.BootDevice.reset hb final.ticks out dev⟩,
    final.cpu,final.stage,covered,fun h => nomatch h⟩

variable {j : Nat}

theorem shutdownReportTx (h : AdminCaller w e sig b i x)
    (hb : Booted pin w e b) (pre : AdminPrefix w e sig b i x)
    (cur : RunMac.Cursor w e sig b i x) (mac : NicAdmin.Mac.Recovering x)
    (pc : x.cpu.RIP = 0x208ed0) (sp : x.cpu.GPR[4] = 0x123fe90)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11)
    (prior : RunIngress.BootCoverage e sig b i) (before : NicExec.BeforePost e sig b i x) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (Assembly.Slice.AtTxReport w e sig b) := by
  obtain ⟨p,q,a,k,ret,lo,hi,report,saved⟩ := h.caller
  have plan := NicExec.reportOfflineBootTrace hb.2.1 hb (cur.beforeTx hb) h.ready
    pc sp h.off report.session.nonzero saved bound
  have logged := planPairedWith (w := w)
    (H := Span e sig (PC.protect (NicExec.ShutdownStep w e sig)) i x) plan (.zero _ _)
    (fun edge step path => ⟨step.1.modelReplay,path.snoc edge step⟩)
  apply (logged.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ s => Assembly.Tick.nicShutdown s.1.1)).weaken
  rintro j y ⟨⟨str,out,dev,log⟩,path⟩
  have checks := log.bootSpanOfQuiet h.ready.dma (cur.beforeTx hb).idle
    (fun q => mac.cover before q)
  have covered := prior.extend cur.state cur.covers checks
  obtain ⟨_,_,_,_,clear,write,rest⟩ := log.toThroughReset
  have prefix' := pre.shutdown hb path
  have raw := path.map (Q := NicExec.ShutdownStep w e sig) fun _ _ _ _ _ s => s.1
  have silent := mac.beforeReset h.ready.dma clear write rest
  have cursor := NicExec.shutdownCursor cur out.live raw silent
  have back := raw.fold (fun _ v => FlowCert.DmaBacked v.cpu.external) h.ready.dmaBacked
    (fun _ _ _ _ old edge step => step.dmaBacked edge old)
  have after := report.through (raw.map fun _ _ _ _ edge s => s.beforeConsole edge)
    out.live out.frame
  exact ⟨false,⟨⟨p,q,a,k,ret,lo,hi,after,x,_,out⟩,h.files.nic hb.1 out.frame,back,
    str.ready h.strings,prefix'.before,h.tables.trans (out.frame.mono fun _ => Gdt.fixed hb.1),
    NicAdmin.Mac.Continuing.offline cursor dev,cursor.fresh.hist,
    DmaRun.BootDevice.reset hb prefix'.ticks out dev⟩,prefix'.cpu,prefix'.stage,covered,fun h => nomatch h⟩

end Kernel.Proofs.Direct.RunGuardCold
