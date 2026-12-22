import Kernel.Proofs.RunGuardAdminPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions BootPair Registry

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x z : PlatformState} {p l t start i k : Nat} {r : Regs}

theorem reportAfterRssFixed (hb : Booted pin w e b) (ret : Ramfs.Returned w e sig b p l a)
    (lo : 62 ≤ t) (hi : t+10+Paging.cost ≤ l)
    (c : NicExec.Admin.Cursor w e sig b t a.cpu.GPR start 10 i x)
    (post : NicExec.Queue.PostedRss w e sig b r i x k z)
    (path : Span e sig (PC.protect (NicExec.AdminCheck w e sig)) i x k z)
    (bp : r[5] = 0x123ffd0) :
    Resume.Plan e sig (Assembly.Tick w e sig b) k z (fun j y =>
      Assembly.Slice.AtAdminReport w e sig b j y ∧ Frame (nicFixed w) x.cpu.external y.cpu.external) := by
  have idle := c.caller.events.idle
  have req : NicBar.LinkDisable.Request x.nic.dev :=
    ⟨idle.read,idle.tail,idle.pending,⟨FlowCert.txSq,c.pre.layout.tx,rfl⟩,
      c.pre.head,c.pre.layout.ready,c.pre.clean,c.pre.layout.enabled,
      c.pre.layout.openAQ⟩
  have path' := NicBar.LinkRoute.afterRss hb c.caller post path bp c.caller.report.session.nonzero
    c.trail.flag c.trail.events c.marks (c.credit (by decide))
    (by rw [c.pre.layout.groups (by decide)]; decide) req
  exact (path'.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ s => s.1)).weaken
    fun out => ⟨out.assembly hb ret lo hi c.caller c.trail.tables c.trail.pre.cpu c.trail.pre.stage,
      out.fixed⟩

theorem failedFixed (hb : Booted pin w e b) (ret : Ramfs.Returned w e sig b p l a)
    (lo : 62 ≤ t) (hi : t+10+Paging.cost ≤ l)
    (failed : NicExec.Admin.Failed w e sig b t a.cpu.GPR i x) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (fun j y =>
      Assembly.Slice.AtAdminReport w e sig b j y ∧ Frame (nicFixed w) x.cpu.external y.cpu.external) := by
  have plan := NicExec.reportOfflineTrace hb.2.1 hb failed.tx failed.ready failed.pc failed.sp
    failed.off failed.report.session.nonzero failed.saved failed.bound
  have logged := planPairedWith (w := w)
    (H := Span e sig (PC.protect (NicExec.ShutdownStep w e sig)) i x) plan (.zero _ _)
    (fun edge step path => ⟨step.1.modelReplay,path.snoc edge step⟩)
  apply (logged.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ s => Assembly.Tick.nicShutdown s.1.1)).weaken
  rintro j y ⟨⟨str,out,dev,_⟩,path⟩
  have final := failed.pre.shutdown hb path
  have raw := path.map (Q := NicExec.ShutdownStep w e sig) fun _ _ _ _ _ s => s.1
  have adopted := (failed.mac.through hb.1 failed.tx.cover failed.tx.state raw
    (fun s => NicBar.LinkRoute.Step.mac (w := w) (sig := sig) (.inl s))).1
  have back := raw.fold (fun _ v => FlowCert.DmaBacked v.cpu.external) failed.ready.dmaBacked
    (fun _ _ _ _ old edge step => step.dmaBacked edge old)
  have after := failed.report.through (raw.map fun _ _ _ _ edge s => s.beforeConsole edge)
    out.live out.frame
  exact ⟨⟨false,⟨⟨p,l,a,t,ret,lo,hi,after,x,_,out⟩,failed.files.nic hb.1 out.frame,back,
    str.ready failed.strings,final.before,failed.tables.trans (out.frame.mono fun _ => Gdt.fixed hb.1),
    .adopted adopted,adopted.history,DmaRun.BootDevice.reset hb final.ticks out dev⟩,
    final.cpu,final.stage⟩,out.frame⟩

end Kernel.Proofs.Direct.RunGuardCold
