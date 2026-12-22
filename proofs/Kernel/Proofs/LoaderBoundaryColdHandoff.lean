import Kernel.Proofs.LoaderBoundaryColdHigh
import Kernel.Proofs.LoaderBoundaryColdImage
import Kernel.Proofs.LoaderBoundaryColdEnter
import Kernel.Proofs.LoaderBoundaryColdJournals
import Kernel.Proofs.DmaRunValidate

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable Kernel.Spec.Elf Registry
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure AtHandoff (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  arrival : Arrival w e b (ServiceImage w model (view b)) c
  handoff : ColdHandoff w e b c
  domain : restricted w c.cpu.external
  span : Span e sig (ColdEvidence w e sig) i b j c
  covered : CoveredPrefix e sig model j
  state : traceWith e sig model j = c
  before : PC.Before (traceWith e sig model) j
  tables : UserRun.TableFrame model c

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c : PlatformState} {i j : Nat} {up : Bool}

theorem AtHandoff.console (h : AtHandoff w e sig model i b j c) :
    Joined w e b (ServiceConsole w model (view b)) c :=
  h.arrival.1.weaken fun _ s => s.console

theorem AtHandoff.fields (h : AtHandoff w e sig model i b j c) :
    (UserState.System b.cpu → UserState.System c.cpu) ∧ SlotModel.DataKept b c :=
  coldSystem h.span

theorem AtHandoff.steps (h : AtHandoff w e sig model i b j c) :
    Span e sig (ColdStep w e sig) i b j c :=
  h.span.map fun _ _ _ _ _ step => step.step h.arrival.1.1.cpu.world

theorem AtHandoff.journals (h : AtHandoff w e sig model i b j c)
    (past : KeyHandoff.Journals e sig model i) (atI : traceWith e sig model i = b) :
    KeyHandoff.Journals e sig model j :=
  coldJournals past atI h.span

theorem AtHandoff.device (h : AtHandoff w e sig model i b j c) (hb : Booted pin w e model)
    (pre : DmaRun.BootDevice e sig model up i b) : DmaRun.BootDevice e sig model up j c := by
  have tracked := h.steps.map (Q := DmaTracked RoleWrites w e sig) fun _ _ _ _ _ step => step.1.1.1
  refine pre.tracked hb tracked (h.console.consoleNic.mono ?_)
  intro p hp
  unfold RunService.CounterBytes Window at hp
  unfold Window
  omega

theorem ColdEvidence.service (hw : valid w)
    (path : Resume.Plan e sig (ColdEvidence.controlled w e sig) i b
      (fun _ c => Arrival w e b (ServiceImage w model (view b)) c))
    (hm : restricted w b.cpu.external) (metadata : Metadata.Backed b.cpu.external)
    (atI : traceWith e sig model i = b) (cov : CoveredPrefix e sig model i)
    (before : PC.Before (traceWith e sig model) i) (prior : UserRun.TableFrame model b) :
    Resume.Plan e sig (Assembly.Tick w e sig model) i b (AtHandoff w e sig model i b) := by
  apply (ColdEvidence.handoff hw path hm metadata (fun _ h => h.console.handoff)
    atI cov before prior).weaken
  rintro j c ⟨arr,handoff,rest,span,covered,atJ,pc,tables⟩
  exact ⟨arr,handoff,rest,span,covered,atJ,pc,tables⟩

end Kernel.Proofs.Direct.LoaderBoundary
