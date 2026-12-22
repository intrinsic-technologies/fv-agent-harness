import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.RunGuardOffline
import Kernel.Proofs.KeyWipeBridgeResetCpu
import Kernel.Proofs.LoaderBoundaryColdReport
import Kernel.Proofs.DmaRunBootDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore.Handoff BootPair
open KeyHandoff (WipeCpu StagePrefix)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

structure AdminReport (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (up : Bool) : Prop where
  caller : ∃ p l a k, Ramfs.Returned w e sig b p l a ∧ 62 ≤ k ∧ k+10+Paging.cost ≤ l ∧
    BeforeReport w e sig b k i x ∧ ∃ d v, NicExec.AtReport w e sig b d a.cpu.GPR up v i x
  files : BootFiles w x.cpu.external
  back : FlowCert.DmaBacked x.cpu.external
  strings : StringReady x
  before : Registry.PC.Before (traceWith e sig b) i
  tables : UserRun.TableFrame b x
  mac : NicAdmin.Mac.Continuing w e sig b i
  hist : MacLog.At w e sig b i
  device : DmaRun.BootDevice e sig b up i x

structure AdminReported (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (up : Bool)
    (j : Nat) (y : PlatformState) : Prop where
  caller : ∃ p l a k, Ramfs.Returned w e sig b p l a ∧ 62 ≤ k ∧ k+10+Paging.cost ≤ l ∧
    Reported w e sig b a.cpu.GPR up k i x j y
  path : Span e sig (Registry.PC.protect (Console.Report.Check Kernel.Proofs.selectedDestination w e sig b)) i x j y
  strings : StringReady y
  before : Registry.PC.Before (traceWith e sig b) j
  tables : UserRun.TableFrame b y
  mac : NicAdmin.Mac.Continuing w e sig b j
  hist : MacLog.At w e sig b j
  device : DmaRun.BootDevice e sig b up j y
  cpu : WipeCpu b.cpu y.cpu
  stage : Span e sig (StagePrefix e sig) 0 b j y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {i : Nat} {up : Bool}

theorem AdminReport.run (h : AdminReport w e sig b i x up)
    (hb : Booted pin w e b) (cpu : WipeCpu b.cpu x.cpu)
    (stage : Span e sig (StagePrefix e sig) 0 b i x) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (AdminReported w e sig b i x up) := by
  obtain ⟨p,l,a,k,ret,lo,hi,pre,_,_,out⟩ := h.caller
  have mem : LaunchMemory w x := ⟨pre.roles.domain,out.live.dma,h.back⟩
  have load := pre.loaderMemory h.files.fs h.files.dir h.files.back
  have pos := pre.serial.pos
  have report := Console.Report.runFramed hb.2.1 pos out.pc out.sp out.ret
    out.status out.count h.hist pre.serial.empty
  have logged := planPairedWith (w := w)
    (H := Span e sig (Registry.PC.protect (Console.Report.Check Kernel.Proofs.selectedDestination w e sig b)) i x)
    report (.zero _ _) (fun edge step path => ⟨step.1.modelReplay,path.snoc edge step⟩)
  apply (logged.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ step => step.1.1.tick)).weaken
  rintro j y ⟨⟨done,str⟩,path⟩
  have after := reportThrough mem done.path
  have exit : Reported w e sig b a.cpu.GPR up k i x j y :=
    ⟨done,⟨done.pos.ready,done.pos.map.root,done.pos.map.boot,after.backed⟩,
      LoaderMemory.caller hb.1 out.saved done.frame,
      load.afterReport hb.1 done.pos.ready.cpu.present done.frame after.domain⟩
  have prior := h.before.through pos.atIndex pos.covered path
  obtain ⟨mode,hist,_⟩ := exit.entryMac pos.atIndex pos.covered h.mac h.hist
  refine ⟨⟨p,l,a,k,ret,lo,hi,exit⟩,path,str.ready h.strings,prior,
    h.tables.trans (Registry.Gdt.reportSpan done.path),mode,hist,h.device.report hb done,?_,?_⟩
  · exact done.path.fold (fun _ z => WipeCpu b.cpu z.cpu) cpu
      (fun _ _ _ _ old _ step => old.trans (LoaderBoundary.reportCpu step))
  · have ticks := (path.traced pos.atIndex pos.covered).2.2
    exact KeyHandoff.extendStage hb stage path prior
      (fun t low high => (ticks t low high).1.ring)
      (fun step dma bar edge => ⟨step.1.staging hb.1 dma bar edge,KeyHandoff.Clean.report step.1⟩)

end Kernel.Proofs.Direct.RunGuardCold
