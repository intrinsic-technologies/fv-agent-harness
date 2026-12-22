import Harness.Proofs.ProcessWorkspaceStartViewFileChmodTables
import Kernel.Proofs.ProcessFilesOpenResult
import Kernel.Proofs.RunGuardFreshKeepPoll
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Spec.Execution Kernel.Proofs.Direct

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j m t l : Nat} {ip : BitVec 64}

private theorem openAtTables (ans : ProcessFiles.OpenAt w e sig b j i ip t c) :
    Frame (c6iMetalLayout.slotTables i).contains
      (Kernel.Proofs.Checked.Execution.traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨reply,_⟩ := ans
  obtain ⟨_,_,_,ent,_,_,keep,_⟩ := reply.route
  intro p hp
  have area := (UserState.PageReads.slot hp).1
  exact (RunGuardCold.Fresh.FreshKeepW.tables keep p area).trans (ent.frame p (Inputs.tables area))

theorem fileOpenTables (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (_next : ProcessView.Next (traceWith e sig b) i j l)
    (_regs : ProcessView.Registers (traceWith e sig b) j l)
    (_num : ProcessView.Files.Number (traceWith e sig b j) i)
    (nr : ProcessView.nr (traceWith e sig b) j = 4)
    (_jm : j < m) (_mt : m ≤ t) (tl : t < l)
    (arr : ProcessFiles.Arrived w e sig b j i ip (ProcessView.nr (traceWith e sig b) j)
      m (traceWith e sig b m))
    (app : ProcessView.Files.Applied (traceWith e sig b) j t)
    (_ax : (traceWith e sig b l).cpu.GPR[0] = (traceWith e sig b t).cpu.GPR[0]) :
    Frame (c6iMetalLayout.slotTables i).contains
      (traceWith e sig b m).cpu.external (traceWith e sig b t).cpu.external := by
  apply fileTablesOfResult boot (cov.mono (Nat.le_of_lt tl)) call nr arr app
  intro n pc ent issued number allowed order seen
  have cap := allowed (by unfold ProcessFiles.CheckedNumber; decide)
  obtain ⟨u,le,applied,ans⟩ := ProcessFiles.openResult ent issued number cap order (.inr seen)
  exact ⟨u,le,applied,openAtTables ans⟩

end Harness.Proofs.ProcessWorkspace.StartView
