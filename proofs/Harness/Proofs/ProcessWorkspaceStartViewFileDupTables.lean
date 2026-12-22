import Harness.Proofs.ProcessWorkspaceStartViewFileChmodTables
import Kernel.Proofs.ProcessFilesDup
import Kernel.Proofs.SysCallDup2Keep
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

private theorem dupAtTables (ans : ProcessFiles.DupAt w e sig b j i ip t c) :
    Frame (c6iMetalLayout.slotTables i).contains
      (Kernel.Proofs.Checked.Execution.traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,src,_,_,_,_,_,_,_,fresh,hd,mt,_,_,_,_,_,_,_,_,_,ex,_,vm⟩ := ans
  have start := RunGuardCold.Fresh.toEntry fresh hd mt
  intro p hp
  have area := (UserState.PageReads.slot hp).1
  have inp := Inputs.tables area
  have high : (0x123ff18 : BitVec 64).toNat ≤ p.toNat :=
    Nat.le_trans (by decide : (0x123ff18 : BitVec 64).toNat ≤ 0x1a00000) area.1
  have before := (start p ⟨inp,SlotModel.ClockRow.protected_outsideCall (.inl area)⟩).trans
    (src.frame p inp)
  exact (vm.mem p inp).trans ((ex.frame p (SlotModel.FsRecovery.Close.fixed_high
    SlotModel.FsRun.Dup2.room96 high)).trans before)

theorem fileDupTables (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (_next : ProcessView.Next (traceWith e sig b) i j l)
    (_regs : ProcessView.Registers (traceWith e sig b) j l)
    (_num : ProcessView.Files.Number (traceWith e sig b j) i)
    (nr : ProcessView.nr (traceWith e sig b) j = 28)
    (_jm : j < m) (_mt : m ≤ t) (tl : t < l)
    (arr : ProcessFiles.Arrived w e sig b j i ip (ProcessView.nr (traceWith e sig b) j)
      m (traceWith e sig b m))
    (app : ProcessView.Files.Applied (traceWith e sig b) j t)
    (_ax : (traceWith e sig b l).cpu.GPR[0] = (traceWith e sig b t).cpu.GPR[0]) :
    Frame (c6iMetalLayout.slotTables i).contains
      (traceWith e sig b m).cpu.external (traceWith e sig b t).cpu.external := by
  apply fileTablesOfResult boot (cov.mono (Nat.le_of_lt tl)) call nr arr app
  intro n pc ent issued number _allowed order seen
  obtain ⟨u,le,applied,ans⟩ := ProcessFiles.dupResult ent issued number order (.inr seen)
  exact ⟨u,le,applied,dupAtTables ans⟩

end Harness.Proofs.ProcessWorkspace.StartView
