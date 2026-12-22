import Kernel.Proofs.ProcessFilesRefusal
import Kernel.Proofs.ProcessFilesPool
import Kernel.Proofs.ProcessFilesFrame
import Kernel.Proofs.ProcessFilesUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.SymbolRegions
open SlotModel.SysTransition (PidStep OutsideCall)
open Schedule (OutsideTF procTF_nat)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t l : Nat} {ip : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem metaOut {p : Addr} (hp : FsRun.Metadata p) : OutsideCall i p := by
  have := i.isLt
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  rcases hp with h | h
  · unfold Window at h
    omega
  · omega

theorem DeniedAt.headers (ans : DeniedAt w e sig b j i ip t c) :
    MetaAgree (Checked.Execution.traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,ent,_,_,_,_,z,⟨_,fresh,rej⟩,mt⟩ := ans
  apply MetaAgree.of_agreeOn (reads := ramfsInvSupport) _ (by simp [ramfsInvSupport])
  apply FsRun.metadata_agreement
  intro p hp
  have inp := FsRun.Records.input (FsRun.TableBytes.records (.inl hp))
  have endRead := mt.mem p inp
  rw [rej.mem] at endRead
  exact endRead.trans ((fresh.afterPush.frame p (metaOut hp)).trans (ent.frame p inp))

theorem DeniedAt.pool (ans : DeniedAt w e sig b j i ip t c)
    (hw : valid w) (initial : Frame c6iMetalLayout.ramfsPool.contains
      (Checked.Execution.traceWith e sig b j).cpu.external
      (Checked.Execution.traceWith e sig b (j+1)).cpu.external) :
    Frame c6iMetalLayout.ramfsPool.contains
      (Checked.Execution.traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨k,a,pre,_,body,_⟩ := ans
  have span : Span e sig (PidStep w e sig) k a t c :=
    (SlotModel.SysTransition.Driver.Framed.Step.path body).map fun _ _ _ _ _ h => .inr h
  exact initial.trans (poolSpan hw (pre.trans span))

omit [Kernel.Proofs.NetworkConfig] in
theorem physicalApplied (sim : Refinement.Match e sig b) (cov : CoveredPrefix e sig b t)
    (answer : Applied (Checked.Execution.traceWith e sig b) j t) :
    Applied (traceWith e sig b) j t := by
  refine ⟨answer.order,?_,?_,?_⟩
  · intro u lo hi
    rw [sim.state (cov.mono hi)]
    exact answer.kernel _ lo hi
  · rw [sim.state cov]
    exact answer.pc
  · intro u lo hi
    rw [sim.state (cov.mono (Nat.le_of_lt hi))]
    exact answer.first _ lo hi

theorem deniedPhysical (hb : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (num : CheckedNumber (traceWith e sig b j).cpu.GPR[0].toNat)
    (cap : Transport.procField ProcessView.link (traceWith e sig b j) i
      ProcessView.link.procFsCapOff = 0)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧
      (traceWith e sig b t).cpu.GPR[0] = 0xfffffffffffffff3 ∧
      ProcessView.Files.Effect (traceWith e sig b) i j t := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
  have pre := sim.state (cov.mono (Nat.le_of_lt lt))
  rw [pre] at num cap
  rw [sim.state cov] at seen
  obtain ⟨t,le,app,ans⟩ := denialResult issued num cap lt seen
  have last := sim.state (cov.mono le)
  have answer := ans.result.2.2
  have headers := ans.headers
  have pool := ans.pool hb.1 (ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp))))
  have fs := ent.src.resources.tables.boot.fs
  rw [← last] at answer
  rw [← pre,← last] at headers pool
  rw [← pre] at fs
  exact ⟨t,le,physicalApplied sim (cov.mono le) app,answer,refused fs headers pool answer⟩

theorem deniedApplied (hb : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (num : CheckedNumber (traceWith e sig b j).cpu.GPR[0].toNat)
    (cap : Transport.procField ProcessView.link (traceWith e sig b j) i
      ProcessView.link.procFsCapOff = 0)
    (app : Applied (traceWith e sig b) j t) :
    (traceWith e sig b t).cpu.GPR[0] = 0xfffffffffffffff3 ∧
      ProcessView.Files.Effect (traceWith e sig b) i j t := by
  obtain ⟨u,_,first,res⟩ := deniedPhysical hb cov call num cap app.order (.inr app.pc)
  exact unique first app ▸ res

end Kernel.Proofs.Direct.ProcessFiles
