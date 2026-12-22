import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.FlowCertTransportEarlyRendered
import Kernel.Proofs.FlowCertTransportEarlyBootPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

open BootPair RunGuardCold
open KeyHandoff (WipeCpu StagePrefix)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {i : Nat} {up : Bool}

theorem serialReturnKept (h : AdminReport w e sig b i x up)
    (hb : Booted pin w e b) (cpu : WipeCpu b.cpu x.cpu)
    (stage : Span e sig (StagePrefix e sig) 0 b i x) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x (AdminReported w e sig b i x up) := by
  obtain ⟨p,l,a,k,ret,lo,hi,pre,_,_,out⟩ := h.caller
  have mem : LaunchMemory w x := ⟨pre.roles.domain,out.live.dma,h.back⟩
  have load := pre.loaderMemory h.files.fs h.files.dir h.files.back
  have pos := pre.serial.pos
  have report := Serial.strings (Serial.Report.run hb.2.1 pos out.pc out.sp out.ret
    out.status out.count h.hist pre.serial.empty)
  have logged := planPairedWith (w := w)
    (H := Span e sig (Registry.PC.protect (Console.Report.Check Kernel.Proofs.selectedDestination w e sig b)) i x)
    report (.zero _ _) (fun edge step path => ⟨step.logged.1.modelReplay,path.snoc edge step.logged⟩)
  apply (logged.map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ step => step.1.relabel step.1.logged.1.tick)).weaken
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

theorem bootReportedKept (hb : Booted pin w e b) (sig : SignalSchedule) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) 0 b
      (fun j y => ∃ i x up, AdminReported w e sig b i x up j y) := by
  apply (bootReportKept hb sig).bind
  rintro k c ⟨on,report,cpu,stage⟩
  exact (serialReturnKept report hb cpu stage).weaken fun out => ⟨k,c,on,out⟩

end Kernel.Proofs.Direct.NetRun.Early
