import Kernel.Proofs.RunGuardHostShutdown
import Kernel.Proofs.NicBarLinkPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions BootPair Registry KeyHandoff

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x : PlatformState} {p l i t : Nat}

theorem AdminPrefix.rejectedAfterMac (pre : AdminPrefix w e sig b i x)
    (hb : Booted pin w e b) (ret : Ramfs.Returned w e sig b p l a)
    (lo : 62 ≤ t) (hi : t+10+Paging.cost ≤ l)
    (tables : UserRun.TableFrame b x) (report : BeforeReport w e sig b t i x)
    (files : BootFiles w x.cpu.external) (strings : EntryRestore.Handoff.StringReady x)
    (tx : EgressRun.BeforeTx e sig b i x) (mac : EgressRun.Adopted w e sig b i)
    (ready : NicBar.Ready w e x) (off : memLoad x.cpu.external 0x62a9d8 32 = 0)
    (saved : NicExec.Saved a.cpu.GPR x.cpu.external)
    (pc : x.cpu.RIP = 0x208ed0) (sp : x.cpu.GPR[4] = 0x123fe90)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (Assembly.Slice.AtAdminReport w e sig b) := by
  have plan := NicExec.reportOfflineTrace hb.2.1 hb tx ready pc sp off report.session.nonzero saved bound
  have logged := planPairedWith (w := w)
    (H := Span e sig (PC.protect (NicExec.ShutdownStep w e sig)) i x) plan (.zero _ _)
    (fun edge step path => ⟨step.1.modelReplay,path.snoc edge step⟩)
  apply (logged.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ s => Assembly.Tick.nicShutdown s.1.1)).weaken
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

end Kernel.Proofs.Direct.RunGuardCold
