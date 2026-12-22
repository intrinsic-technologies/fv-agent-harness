import Kernel.Proofs.ProcessFilesChmodSource
import Kernel.Proofs.ProcessFilesChmodWords
import Kernel.Proofs.SlotModelFresh
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Spec.Execution Kernel.Proofs.Direct

open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j m t l : Nat} {ip : BitVec 64}

local notation "checkedTrace" => Kernel.Proofs.Checked.Execution.traceWith

theorem fileReplyTables (reply : RunGuardCold.Fresh.Replied w e sig b j i ip t c) :
    Frame (c6iMetalLayout.slotTables i).contains
      (checkedTrace e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,ent,_,_,keep,_⟩ := reply.route
  intro p hp
  have area := (UserState.PageReads.slot hp).1
  exact (RunGuardCold.Fresh.FreshKeep.tables keep p area).trans (ent.frame p (Inputs.tables area))

private theorem refusalTables (ans : ProcessFiles.DeniedAt w e sig b j i ip t c) :
    Frame (c6iMetalLayout.slotTables i).contains
      (checkedTrace e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,ent,_,_,_,_,_,⟨_,fresh,rej⟩,mt⟩ := ans
  intro p hp
  have area := (UserState.PageReads.slot hp).1
  have inp := Inputs.tables area
  have finish := mt.mem p inp
  rw [rej.mem] at finish
  exact finish.trans ((fresh.afterPush.tables p area).trans (ent.frame p inp))

theorem fileTablesOfResult {num : Nat} (boot : Booted pin w e b)
    (cov : CoveredPrefix e sig b t)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (nr : ProcessView.nr (traceWith e sig b) j = num)
    (arr : ProcessFiles.Arrived w e sig b j i ip (ProcessView.nr (traceWith e sig b) j)
      m (traceWith e sig b m))
    (app : ProcessView.Files.Applied (traceWith e sig b) j t)
    (body : ∀ {n : Nat} {pc : Addr}, PhysicalEntry LiveQueueVisits w e sig b j i →
      IssuedCall w e sig b j i n pc → (checkedTrace e sig b j).cpu.GPR[0].toNat = num →
      (ProcessFiles.CheckedNumber num →
        ProcessRun.field (checkedTrace e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0) →
      j < t → (checkedTrace e sig b t).cpu.RIP = 0x200cae →
      ∃ u ≤ t, ProcessView.Files.Applied (checkedTrace e sig b) j u ∧
        Frame (c6iMetalLayout.slotTables i).contains
          (checkedTrace e sig b j).cpu.external (checkedTrace e sig b u).cpu.external) :
    Frame (c6iMetalLayout.slotTables i).contains
      (traceWith e sig b m).cpu.external (traceWith e sig b t).cpu.external := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued boot (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have numAt : (checkedTrace e sig b j).cpu.GPR[0].toNat = num := by
    rw [← pre]
    exact nr
  have seen := app.pc
  rw [sim.state cov] at seen
  have found : ∃ u ≤ t, ProcessView.Files.Applied (checkedTrace e sig b) j u ∧
      Frame (c6iMetalLayout.slotTables i).contains
        (checkedTrace e sig b j).cpu.external (checkedTrace e sig b u).cpu.external := by
    by_cases deny : ProcessFiles.CheckedNumber num ∧
        ProcessRun.field (checkedTrace e sig b j) i ProcessRun.lm.procFsCapOff = 0
    · have checked := deny.1
      rw [← numAt] at checked
      obtain ⟨u,le,applied,ans⟩ := ProcessFiles.denialResult issued checked deny.2 app.order (.inr seen)
      exact ⟨u,le,applied,refusalTables ans⟩
    exact body ent issued numAt (fun ck cap => deny ⟨ck,cap⟩) app.order seen
  obtain ⟨u,le,applied,fr⟩ := found
  have same := ProcessFiles.unique (ProcessFiles.physicalApplied sim (cov.mono le) applied) app
  subst u
  have start := arr.pathTables (a := traceWith e sig b m) (.refl _)
  rw [sim.state cov]
  exact fun p hp => (fr p hp).trans (start p hp).symm

theorem fileChmodTables (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (_next : ProcessView.Next (traceWith e sig b) i j l)
    (_regs : ProcessView.Registers (traceWith e sig b) j l)
    (_num : ProcessView.Files.Number (traceWith e sig b j) i)
    (nr : ProcessView.nr (traceWith e sig b) j = 10)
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
  obtain ⟨u,le,applied,ans⟩ := ProcessFiles.chmodResult ent issued number cap
    ProcessFiles.chmodSigned order (.inr seen)
  exact ⟨u,le,applied,fileReplyTables ans.1⟩

end Harness.Proofs.ProcessWorkspace.StartView
