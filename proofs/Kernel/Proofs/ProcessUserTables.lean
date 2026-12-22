import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessBoundary
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.PageTable
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {i : Fin 16}

theorem tables (boot : Booted pin w e b) (cov : CoveredPrefix e sig b (k+1))
    (user : ProcessView.User (traceWith e sig b) k i) (p : Fin 16) :
    Frame (c6iMetalLayout.slotTables p).contains
      (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external := by
  have sim : Refinement.Match e sig b := replay boot
  have pre := cov.mono (Nat.le_succ k)
  obtain ⟨here,src⟩ := visit boot pre user
  have step : UserRun.Step w e sig b k (Checked.Execution.traceWith e sig b k) i :=
    (src.user.cpu.stepCases here src.user.system.tables).elim id
      ((src.decodeStack here).mpr (familyDecode here src))
  rcases step.outcome with gap | ⟨y,o,tr⟩
  · exact (sim.covered.mp cov k (Nat.lt_succ_self _) gap).elim
  obtain ⟨_,atY,obs⟩ := tr.edge.actual here.atIndex here.covered
  subst y o
  rw [sim.state pre,sim.state cov]
  exact UserRun.tables (tr.userEdge here step.checked src.user.system.device.boundary).frame p

theorem byteAddress (boot : Booted pin w e b) (cov : CoveredPrefix e sig b (k+1))
    (user : ProcessView.User (traceWith e sig b) k i) (p : Fin 16)
    (v : Nat) (wr : Bool) (a : BitVec 64) :
    userByteAddress (traceWith e sig b (k+1)).cpu.external p v wr a ↔
      userByteAddress (traceWith e sig b k).cpu.external p v wr a := by
  have tree := (ready boot (cov.mono (Nat.le_succ k)) user).slot.image.slots p
  have walk := tree.holds.walk_frame (tables boot cov user p)
  have same : walkUserVa (traceWith e sig b (k+1)).cpu.external (c6iMetalLayout.slotPml4 p) v =
      walkUserVa (traceWith e sig b k).cpu.external (c6iMetalLayout.slotPml4 p) v := by
    unfold walkUserVa
    cases vaIndices v with
    | mk l rest =>
      rcases rest with ⟨m,n,o⟩
      exact walk l m n o
  unfold userByteAddress
  rw [same]

end Kernel.Proofs.Direct.ProcessBoundary
