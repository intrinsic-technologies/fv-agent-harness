import Kernel.Proofs.ProcessFilesWriteCountResult
import Kernel.Proofs.ProcessFilesReadReady
import Kernel.Proofs.ProcessFilesPhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open SlotModel.SysRead
open ProcessView.Files (Applied File Inode Description)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t : Nat} {ip : Addr}
  {o : Description} {u : Inode} {x z : View} {s ret : Addr}

theorem writeNoRetry (hb : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 1)
    (app : Applied (traceWith e sig b) j t) :
    (traceWith e sig b t).cpu.GPR[0] ≠ 0xfffffffffffffff5 := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  obtain ⟨m,le,applied,ans⟩ := countedResult ent issued (by rw [← pre]; exact nr)
    app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  rw [sim.state cov]
  exact ans.noRetry

end Kernel.Proofs.Direct.ProcessFiles
