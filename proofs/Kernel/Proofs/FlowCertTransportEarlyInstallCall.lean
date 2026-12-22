import Kernel.Proofs.FlowCertTransportEarlyHandoff
import Kernel.Proofs.AssemblySliceAdmin
import Kernel.Proofs.FlowCertTransportEarlyReported
import Kernel.Proofs.FlowCertTransportEarlyRoles

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry
open LoaderBoundary (Arrival AtHandoff ColdEvidence ScrubInput)
open EntryRestore.Handoff (StringReady)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c : PlatformState} {i k n : Nat} {r : Regs} {up : Bool}

variable (exit : BootPair.Reported w e sig model r up k n a i b)
include exit

theorem imagePlan (hb : Booted pin w e model) (bp : r[5] = 0x123fff0)
    (strings : StringReady b) :
    Resume.Plan e sig (SafeKept (ColdEvidence.controlled w e sig)) i b
      (fun _ c => Arrival w e b (Loader.Image w model (view b)) c) := by
  have first := Cold.launchValidateCold (sig := sig) (i := i)
    hb exit.kept.roles.loader exit.ready exit.done.restored.pc exit.done.restored.sp
    exit.saved bp exit.kept.roles.memory exit.kept.fs strings
  refine Cold.appendSafe (first.map (fun _ _ _ _ _ check => check.toSafe)).plan ?_
  rintro j c y linked ready ⟨x,entered,validation,data⟩ mt fr
  exact Image.throughRoles hb.2.1 linked ready entered exit.kept.dir ⟨validation,data⟩ mt fr

theorem handoff (hb : Booted pin w e model) (bp : r[5] = 0x123fff0)
    (strings : StringReady b) (before : PC.Before (traceWith e sig model) i)
    (prior : UserRun.TableFrame model b) :
    Resume.Plan e sig (SafeKept (Assembly.Tick w e sig model)) i b (fun j c =>
      AtHandoff w e sig model i b j c ∧ Frame BudgetBytes a.cpu.external c.cpu.external) := by
  apply (loaderHandoff hb.1 (imagePlan exit hb bp strings)
    exit.kept.roles.domain exit.kept.staging (fun _ h => h.1.console.handoff)
    exit.done.pos.atIndex exit.done.pos.covered before prior).weaken
  rintro j c ⟨arr,call,rest,span,covered,atJ,pc,tables⟩
  exact ⟨⟨arr.weaken (fun _ h => h.1),call,rest,span,covered,atJ,pc,tables⟩,
    (Loader.report exit hb.1).trans (Loader.physical arr)⟩

omit exit in
theorem bootInstall (hb : Booted pin w e model) (sig : SignalSchedule) :
    Resume.Plan e sig (SafeKept (Assembly.Tick w e sig model)) 0 model
      (Assembly.Slice.AtInstall w e sig model) := by
  apply ((bootReportedKept hb sig).map (Q := SafeKept (Assembly.Tick w e sig model))
    (fun _ _ _ _ _ check => check.toSafe)).bind
  rintro j y ⟨_,_,up,done⟩
  obtain ⟨_,_,_,_,ret,_,_,out⟩ := done.caller
  obtain ⟨seg,sys,dbg⟩ := done.cpu.boot hb
  have pos := out.done.pos
  apply (handoff out hb (ret.start hb).bp done.strings done.before done.tables).weaken
  rintro s z ⟨hand,_⟩
  have key := KeyHandoff.WipeSource.fromHandoff hb done.stage out done.mac done.hist seg hand
  have scrub := hand.install hb (KeyHandoff.stageFrame hb done.stage) out.ready pos.atIndex
    pos.covered out.done.status done.mac done.hist
  exact ⟨up,j,y,hand,key,scrub,hand.fields.1 sys,dbg.transfer hand.fields.2.debugctl,
    hand.device hb done.device⟩

end Kernel.Proofs.Direct.NetRun.Early
