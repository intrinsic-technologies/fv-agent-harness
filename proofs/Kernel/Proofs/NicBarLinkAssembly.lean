import Kernel.Proofs.NicBarLinkPath
import Kernel.Proofs.AssemblySliceAdmin
import Kernel.Proofs.RegistryGdt
import Kernel.Proofs.NicExecQueueContext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkRoute
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry KeyHandoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {i j k t l p : Nat} {o : StepObs}

theorem Step.cpu (h : Step w e sig k x y o) (edge : Edge e sig k x y o)
    (he : EnvValid c6iMetalLayout e) : WipeCpu x.cpu y.cpu := by
  rcases h with shut | (irq | write)
  · have pre : BeforeReset w e sig k x y o := .inr (.inr (.inr shut))
    exact pre.cpu he edge
  · exact .quiet irq.quiet
  obtain ⟨_,issue,svc⟩ := write.service
  exact (WipeCpu.raise x (sig k)).trans (.fixed (issue.fixed svc))

theorem Step.check (h : Step w e sig k x y o) (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : x.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Edge e sig k x y o) : StagePath e sig k x y o ∧ Clean e sig k x y o := by
  rcases h with shut | pub
  · have pre : BeforeReset w e sig k x y o := .inr (.inr (.inr shut))
    exact pre.check hw he dma bar edge
  exact ⟨pub.staging hw dma bar edge,.flag pub⟩

theorem End.assembly (out : End w e sig b a.cpu.GPR i x j y)
    (hb : Booted pin w e b) (ret : Ramfs.Returned w e sig b p l a)
    (lo : 62 ≤ t) (hi : t+10+Paging.cost ≤ l)
    (pre : NicExec.Queue.AtCaller w e sig b t a.cpu.GPR 10 i x)
    (tables : UserRun.TableFrame b x) (cpu : WipeCpu b.cpu x.cpu)
    (stage : Span e sig (StagePrefix e sig) 0 b i x) :
    Assembly.Slice.AtAdminReport w e sig b j y := by
  obtain ⟨up,d,v,call,device⟩ := out.result
  have serial := out.path.map (Q := NicExec.BeforeConsole) fun _ _ _ _ edge s => s.1.console edge
  have report := pre.report.through serial call.live out.fixed
  have past := pre.before.through pre.tx.state pre.tx.cover out.path
  have adopted := (pre.mac.through hb.1 pre.tx.cover pre.tx.state out.path (fun s => s.1.mac)).1
  have backed := out.path.fold (fun _ z => FlowCert.DmaBacked z.cpu.external)
    pre.ready.dmaBacked (fun _ _ _ _ old edge s => s.1.dma edge old)
  have final := out.path.fold (fun _ z => WipeCpu b.cpu z.cpu) cpu
    (fun _ _ _ _ old edge s => old.trans (s.1.cpu edge hb.2.1))
  have ring := (serial.traced pre.tx.state pre.tx.cover).2.2
  have done := extendStage hb stage out.path past (fun n lower upper => (ring n lower upper).1)
    (fun s => s.1.check hb.1 hb.2.1)
  exact ⟨up,⟨⟨p,l,a,t,ret,lo,hi,report,d,v,call⟩,pre.files.nic hb.1 out.fixed,backed,
    out.fields.ready pre.strings,past,tables.trans (out.fixed.mono fun _ => Gdt.fixed hb.1),
    .adopted adopted,adopted.history,device⟩,final,done⟩

end Kernel.Proofs.Direct.NicBar.LinkRoute
