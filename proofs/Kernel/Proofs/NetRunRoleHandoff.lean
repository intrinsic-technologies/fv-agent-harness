import Kernel.Proofs.NetRunRolePlan
import Kernel.Proofs.NetRunConsole
import Kernel.Proofs.LoaderBoundaryColdRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Loader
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

theorem physical (arrived : Arrival w e b (Image w model (view b)) c) :
    Frame BudgetBytes b.cpu.external c.cpu.external := by
  obtain ⟨⟨linked,_,_,⟨_,kept⟩,_,fr⟩,_⟩ := arrived
  exact kept.trans (fr.mono fun _ hp => Inputs.stable linked.cpu.world (BudgetBytes.input hp))

variable (exit : BootPair.Reported w e sig model r up k n a i b)
include exit

theorem report (hw : valid w) : Frame BudgetBytes a.cpu.external b.cpu.external := by
  apply exit.done.frame.mono
  intro p hp
  refine ⟨⟨Inputs.stable hw (BudgetBytes.input hp),?_⟩,?_⟩
  · unfold BudgetBytes Window at hp
    unfold Console.Report.Protected Window
    omega
  · change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
    unfold BudgetBytes Window at hp
    omega

theorem imagePlan (hb : Booted pin w e model) (bp : r[5] = 0x123fff0)
    (strings : StringReady b) :
    Resume.Plan e sig (ColdEvidence.controlled w e sig) i b
      (fun _ c => Arrival w e b (Image w model (view b)) c) := by
  have first := LoaderBoundary.launchValidateCold (sig := sig) (i := i)
    hb exit.kept.roles.loader exit.ready exit.done.restored.pc exit.done.restored.sp
    exit.saved bp exit.kept.roles.memory exit.kept.fs strings
  refine ColdEvidence.append first.plan ?_
  rintro j c y linked ready ⟨x,entered,validation,data⟩ mt fr
  exact throughRoles hb.2.1 linked ready entered exit.kept.dir ⟨validation,data⟩ mt fr

theorem handoff (hb : Booted pin w e model) (bp : r[5] = 0x123fff0)
    (strings : StringReady b) (before : PC.Before (traceWith e sig model) i)
    (prior : UserRun.TableFrame model b) :
    Resume.Plan e sig (Assembly.Tick w e sig model) i b (fun j c =>
      AtHandoff w e sig model i b j c ∧ Frame BudgetBytes a.cpu.external c.cpu.external) := by
  apply (ColdEvidence.handoff hb.1 (imagePlan exit hb bp strings)
    exit.kept.roles.domain exit.kept.staging (fun _ h => h.1.console.handoff)
    exit.done.pos.atIndex exit.done.pos.covered before prior).weaken
  rintro j c ⟨arr,call,rest,span,covered,atJ,pc,tables⟩
  exact ⟨⟨arr.weaken (fun _ h => h.1),call,rest,span,covered,atJ,pc,tables⟩,
    (report exit hb.1).trans (physical arr)⟩

theorem scrub (hb : Booted pin w e model) (bp : r[5] = 0x123fff0)
    (strings : StringReady b) (before : PC.Before (traceWith e sig model) i)
    (prior : UserRun.TableFrame model b)
    (stage : Frame Console.Staging model.cpu.external b.cpu.external)
    (pre : NicAdmin.Mac.Continuing w e sig model i) (hist : MacLog.At w e sig model i) :
    Resume.Plan e sig (Assembly.Tick w e sig model) i b (fun l d =>
      (∃ j c, AtHandoff w e sig model i b j c ∧ ScrubInput w e sig model j c up l d) ∧
      Frame BudgetBytes a.cpu.external d.cpu.external) := by
  apply (handoff exit hb bp strings before prior).bind
  rintro j c ⟨h,kept⟩
  apply (h.install hb stage exit.ready exit.done.pos.atIndex exit.done.pos.covered
    exit.done.status pre hist).plan.weaken
  exact fun post => ⟨⟨j,c,h,post⟩,
    kept.trans (post.frame.mono fun _ hp => BudgetBytes.console hp hb.1)⟩

end Kernel.Proofs.Direct.NetRun.Loader
