import Kernel.Proofs.ProcessFilesChmodSource
import Kernel.Proofs.ProcessFilesClose
import Kernel.Proofs.ProcessFilesPhysical
import Kernel.Proofs.SlotModelFresh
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

private theorem closeAtTables (ans : ProcessFiles.CloseAt w e sig b j i ip t c) :
    Frame (c6iMetalLayout.slotTables i).contains
      (Kernel.Proofs.Checked.Execution.traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,src,_,_,x,_,_,_,fresh,hd,_,_,_,_,_,_,_,_,_,ex,_,vm⟩ := ans
  intro p hp
  have area := (UserState.PageReads.slot hp).1
  have inp := Inputs.tables area
  have high : (0x123ff18 : BitVec 64).toNat ≤ p.toNat :=
    Nat.le_trans (by decide : (0x123ff18 : BitVec 64).toNat ≤ 0x1a00000) area.1
  have before : peek x.ram p =
      peek (Kernel.Proofs.Checked.Execution.traceWith e sig b j).cpu.external p := by
    rw [hd.mem]
    exact (fresh.afterPush.tables p area).trans (src.frame p inp)
  have body := ex.frame SlotModel.FsRecovery.SysClose.room
  exact (vm.mem p inp).trans ((body p (SlotModel.FsRecovery.Close.fixed_high
    SlotModel.FsRecovery.SysClose.room high)).trans before)

theorem fileCloseTables (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (_next : ProcessView.Next (traceWith e sig b) i j l)
    (_regs : ProcessView.Registers (traceWith e sig b) j l)
    (_num : ProcessView.Files.Number (traceWith e sig b j) i)
    (nr : ProcessView.nr (traceWith e sig b) j = 5)
    (_jm : j < m) (_mt : m ≤ t) (tl : t < l)
    (arr : ProcessFiles.Arrived w e sig b j i ip (ProcessView.nr (traceWith e sig b) j)
      m (traceWith e sig b m))
    (app : ProcessView.Files.Applied (traceWith e sig b) j t)
    (_ax : (traceWith e sig b l).cpu.GPR[0] = (traceWith e sig b t).cpu.GPR[0]) :
    Frame (c6iMetalLayout.slotTables i).contains
      (traceWith e sig b m).cpu.external (traceWith e sig b t).cpu.external := by
  have through := cov.mono (Nat.le_of_lt tl)
  have sim := ProcessBoundary.replay (sig := sig) boot
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued boot (through.mono app.order) call
  have pre := sim.state (through.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state through] at seen
  obtain ⟨u,le,applied,ans⟩ := ProcessFiles.closeResult ent issued
    (by rw [← pre]; exact nr) app.order (.inr seen)
  have same := ProcessFiles.unique (ProcessFiles.physicalApplied sim (through.mono le) applied) app
  subst u
  have start := arr.pathTables (a := traceWith e sig b m) (.refl _)
  rw [sim.state through]
  exact fun p hp => (closeAtTables ans p hp).trans (start p hp).symm

end Harness.Proofs.ProcessWorkspace.StartView
