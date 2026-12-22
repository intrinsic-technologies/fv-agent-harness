import Kernel.Proofs.FlowCertTransportEarlyLinkRoute
import Kernel.Proofs.FlowCertTransportEarlyCommands
import Kernel.Proofs.FlowCertTransportEarlyFeatures
import Kernel.Proofs.RunGuardAdminPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open BootPair KeyHandoff RunGuardCold
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {p start : Nat} {r : Regs}

theorem rejectedAfterMacKept (pre : AdminPrefix w e sig b i x)
    (hb : Booted pin w e b) (ret : Ramfs.Returned w e sig b p l a)
    (lo : 62 ≤ t) (hi : t+10+Paging.cost ≤ l)
    (tables : UserRun.TableFrame b x) (report : BeforeReport w e sig b t i x)
    (files : BootFiles w x.cpu.external) (strings : EntryRestore.Handoff.StringReady x)
    (tx : EgressRun.BeforeTx e sig b i x) (mac : EgressRun.Adopted w e sig b i)
    (ready : NicBar.Ready w e x) (off : memLoad x.cpu.external 0x62a9d8 32 = 0)
    (saved : NicExec.Saved a.cpu.GPR x.cpu.external)
    (pc : x.cpu.RIP = 0x208ed0) (sp : x.cpu.GPR[4] = 0x123fe90)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x (Assembly.Slice.AtAdminReport w e sig b) := by
  have plan := offlineTraceKept hb.2.1 hb tx ready pc sp off report.session.nonzero saved bound
  have logged := planPairedWith (w := w)
    (H := Span e sig (PC.protect (NicExec.ShutdownStep w e sig)) i x) plan (.zero _ _)
    (fun edge step path => ⟨step.logged.1.modelReplay,path.snoc edge step.logged⟩)
  apply (logged.map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ s => s.1.relabel (.nicShutdown s.1.logged.1))).weaken
  rintro j y ⟨⟨str,out,dev,_⟩,path⟩
  have final := pre.shutdown hb path
  have raw := path.map (Q := NicExec.ShutdownStep w e sig) fun _ _ _ _ _ s => s.1
  have adopted := (mac.through hb.1 tx.cover tx.state raw
    (fun s => NicBar.LinkRoute.Step.mac (w := w) (sig := sig) (.inl s))).1
  have back := raw.fold (fun _ v => FlowCert.DmaBacked v.cpu.external) ready.dmaBacked
    (fun _ _ _ _ old edge step => step.dmaBacked edge old)
  have after := report.through (raw.map fun _ _ _ _ edge s => s.beforeConsole edge)
    out.live out.frame
  exact ⟨false,⟨⟨p,l,a,t,ret,lo,hi,after,x,_,out⟩,files.nic hb.1 out.frame,back,
    str.ready strings,final.before,tables.trans (out.frame.mono fun _ => Gdt.fixed hb.1),
    .adopted adopted,adopted.history,DmaRun.BootDevice.reset hb final.ticks out dev⟩,
    final.cpu,final.stage⟩

theorem reportAfterRssKept (hb : Booted pin w e b) (ret : Ramfs.Returned w e sig b p l a)
    (lo : 62 ≤ t) (hi : t+10+Paging.cost ≤ l)
    (c : NicExec.Admin.Cursor w e sig b t a.cpu.GPR start 10 i x)
    (post : NicExec.Queue.PostedRss w e sig b r i x k z)
    (path : Span e sig (PC.protect (NicExec.AdminCheck w e sig)) i x k z)
    (bp : r[5] = 0x123ffd0) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) k z (Assembly.Slice.AtAdminReport w e sig b) := by
  exact linkToReportKept hb ret lo hi c.caller c.trail.pre c.trail.tables post path bp
    c.caller.report.session.nonzero c.trail.flag c.trail.events c.marks (c.credit (by decide))
    (by rw [c.pre.layout.groups (by decide)]; decide) c.pre.head c.pre.clean
    c.pre.layout.ready c.pre.layout.enabled ⟨FlowCert.txSq,c.pre.layout.tx,rfl⟩ c.pre.layout.openAQ

theorem adminPathKept (hb : Booted pin w e b) (sig : SignalSchedule) :
    ∀ {i x j y}, HostArmed w e sig b i x j y →
      Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) j y (Assembly.Slice.AtAdminReport w e sig b) := by
  apply adminFromFeaturesKept hb
  intro p l a t i x r ret lo hi pre tables start
  apply (commandsKept start hb pre tables).bind
  intro k z result
  rcases result with failed | ⟨j,y,regs,cursor,post,path,bp⟩
  · exact rejectedAfterMacKept failed.pre hb ret lo hi failed.tables failed.report failed.files
      failed.strings failed.tx failed.mac failed.ready failed.off failed.saved failed.pc
      failed.sp failed.bound
  · exact reportAfterRssKept hb ret lo hi cursor post path bp

end Kernel.Proofs.Direct.NetRun.Early
