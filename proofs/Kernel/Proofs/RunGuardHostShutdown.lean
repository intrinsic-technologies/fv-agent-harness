import Kernel.Proofs.RunGuardHostCommands
import Kernel.Proofs.BootContinuationShutdown
import Kernel.Proofs.ColdGuardPagingNicBacking
import Kernel.Proofs.ColdGuardPagingNicShutdownPC
import Kernel.Proofs.NicAdminMacReset
import Kernel.Proofs.AssemblySliceAdmin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions BootPair Registry KeyHandoff

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y d c : PlatformState} {i j l t : Nat}

theorem AdminPrefix.shutdown (pre : AdminPrefix w e sig b i x) (hb : Booted pin w e b)
    (path : Span e sig (PC.protect (NicExec.ShutdownStep w e sig)) i x j y) :
    AdminPrefix w e sig b j y := by
  obtain ⟨cov,atI,_⟩ := pre.ticks.traced (b₀ := b) rfl covered_zero
  have before := pre.before.through atI cov path
  have ring := path.map (Q := NicExec.BeforeConsole) fun _ _ _ _ edge step =>
    step.1.beforeConsole edge
  have obs := (ring.traced atI cov).2.2
  have logged := path.map (Q := BeforeReset w e sig)
    fun _ _ _ _ _ step => .inr (.inr (.inr step.1))
  exact ⟨pre.ticks.trans (path.map fun _ _ _ _ _ step => Assembly.Tick.nicShutdown step.1),
    extendStage hb pre.stage logged before (fun t lo hi => (obs t lo hi).1)
      (fun step => step.check hb.1 hb.2.1),
    logged.fold (fun _ v => WipeCpu b.cpu v.cpu) pre.cpu
      (fun _ _ _ _ prev edge step => prev.trans (step.cpu hb.2.1 edge)),before⟩

theorem AdminCaller.offline (h : AdminCaller w e sig b i x)
    (hb : Booted pin w e b) (pre : AdminPrefix w e sig b i x)
    (cur : RunMac.Cursor w e sig b i x) (mac : NicAdmin.Mac.Recovering x)
    (pc : x.cpu.RIP = 0x208ed0) (sp : x.cpu.GPR[4] = 0x123fe90)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (Assembly.Slice.AtAdminReport w e sig b) := by
  obtain ⟨p,q,a,k,ret,lo,hi,report,saved⟩ := h.caller
  have plan := NicExec.reportOfflineTrace hb.2.1 hb (cur.beforeTx hb) h.ready
    pc sp h.off report.session.nonzero saved bound
  have logged := planPairedWith (w := w)
    (H := Span e sig (PC.protect (NicExec.ShutdownStep w e sig)) i x) plan (.zero _ _)
    (fun edge step path => ⟨step.1.modelReplay,path.snoc edge step⟩)
  apply (logged.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ s => Assembly.Tick.nicShutdown s.1.1)).weaken
  rintro j y ⟨⟨str,out,dev,log⟩,path⟩
  obtain ⟨_,_,_,_,clear,write,rest⟩ := log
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
    DmaRun.BootDevice.reset hb prefix'.ticks out dev⟩,prefix'.cpu,prefix'.stage⟩

theorem HostDown.report (h : HostDown w e sig b x l d t c) (hb : Booted pin w e b)
    (tail : memLoad d.cpu.external 0x62a9e0 16 = 1) :
    Resume.Plan e sig (Assembly.Tick w e sig b) t c (Assembly.Slice.AtAdminReport w e sig b) := by
  have count : Inside Workspace 0x62a9e0 2 := by direct_guard []
  have now := (h.exit.frame.load (n := 16)
    (count.mono fun _ hp => Inputs.stable hb.1 (.inl hp))).trans tail
  exact h.caller.offline hb h.toAdminPrefix h.cur h.mac h.exit.pc h.exit.sp
    (by rw [now]; decide)

end Kernel.Proofs.Direct.RunGuardCold
