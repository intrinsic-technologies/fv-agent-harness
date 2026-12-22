import Kernel.Proofs.ProcessFilesReadPhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open ProcessView.Files (Applied File Inode Description)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t : Nat} {ip : Addr}
  {o : Description} {u : Inode}

theorem SelectedAt.kind (ans : SelectedAt w e sig b j i ip o t c)
    (ok : 0 ≤ c.cpu.GPR[0].toInt) :
    ofKind (Checked.Execution.traceWith e sig b j).cpu.external o.val = 1 := by
  obtain ⟨_,_,_,h,arr,_,_,_,_,_,_,_,z,result,mt,_⟩ := ans
  rcases result.2 with ⟨kind,_⟩ | ⟨_,dir⟩
  · exact (SlotModel.SysSeek.rowRead arr.records o 4 32 (by decide)).symm.trans kind
  have eq : c.cpu.GPR[0] = z.regs[0] := congrArg (·[0]) mt.regs
  rw [eq,dir.back.result] at ok
  exact False.elim ((by decide : ¬ 0 ≤ SlotModel.SysRead.eisdir.toInt) ok)

theorem readKind (hb : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 0)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (app : Applied (traceWith e sig b) j t)
    (ok : 0 ≤ (traceWith e sig b t).cpu.GPR[0].toInt) :
    (ramReadU32 (traceWith e sig b j).cpu.external
      (Transport.openFileAddr ProcessView.link o.val + 4)).toNat = 1 := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen ok
  rw [pre] at held ⊢
  obtain ⟨m,le,applied,ans⟩ := fileReadResult ent issued held (by rw [← pre]; exact nr)
    app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  have kind := ans.kind ok
  have bound := ofileAddr_bounds o.isLt
  unfold ofKind at kind
  rw [PrepMap.load32 _ (by have addr : (ofileAddr o.val + 4).toNat = (ofileAddr o.val).toNat + 4 := addr_sum _ 4 (by omega); omega)] at kind
  exact congrArg BitVec.toNat kind

end Kernel.Proofs.Direct.ProcessFiles
