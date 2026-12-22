import Kernel.Proofs.ProcessFilesOpenEffectSuccess
import Kernel.Proofs.ProcessFilesDomain
import Kernel.Proofs.ProcessFilesOpenEffectSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Applied Inode Success)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j t : Nat} {p : Fin 16} {ip : Addr}

namespace OpenResult
open SlotModel.FsRun.Open
open SlotModel.FsRun.FamilyFiles (Scratch)

theorem AtReturn.done (out : AtReturn w e sig b j p ip t c)
    (dom : Domain (Checked.Execution.traceWith e sig b j).cpu.external) :
    Done (Checked.Execution.traceWith e sig b j) c p := by
  obtain ⟨_,_,_,h,arr,_,z,v,res,lookup,ret,vm⟩ := out
  rcases ret with err | ⟨y,u,i,d,hs,access,hi,cause,post⟩
  · have kept : Kept z.ram v.ram := by
      refine Kept.table (err.ram.mono ?_)
      intro q hq
      unfold Window at hq
      unfold Scratch Window
      omega
    refine ⟨.ofKept ((ofMeta (records arr res)).trans (kept.trans (actual vm))),.inl ?_⟩
    have neg := err.value
    change (view c).regs[0].toInt < 0
    rw [vm.regs]
    rwa [BitVec.msb_eq_toInt,decide_eq_true_eq] at neg
  have src := origin arr dom.next res hs access
  have found : Found (Checked.Execution.traceWith e sig b j) p z := lookup dom.links hs.ok
  have failed (no : Mode.choice u = none) : c.cpu.GPR[0].toInt < 0 := by
    change (view c).regs[0].toInt < 0
    rw [vm.regs,post.result.ax,Mode.value,no]
    exact (by decide : (-24 : Addr).toInt < 0)
  cases post with
  | ok _ success =>
    rcases cause with ⟨idx,old⟩ | ⟨missing,made⟩
    · exact present (v := ⟨i,hi⟩) src found idx old success vm
    exact created (v := ⟨i,hi⟩) src found missing made (allocated hs made) success vm
  | full no old ex =>
    obtain ⟨a,af,ret⟩ := ex
    rcases cause with ⟨_,existing⟩ | ⟨_,made⟩
    · have start : Kept y.ram a.ram := by
        rw [← existing.tail.ram]
        exact exhausted hi af
      have last : Kept a.ram c.cpu.external := by rw [← ret.ram]; exact actual vm
      exact ⟨.ofKept (src.before.trans (start.trans last)),.inl (failed no)⟩
    rw [made.tail.created] at old
    exact absurd old (by decide)
  | undo no made rollback =>
    rcases cause with ⟨_,existing⟩ | ⟨_,creation⟩
    · exact (made (by rw [existing.tail.created]; decide)).elim
    have init := allocated hs creation
    obtain ⟨rest,keep⟩ := released hi rollback vm
    refine ⟨Changes.atSlot (v := ⟨i,hi⟩) (src.before.rest.trans (init.other.trans rest)) ?_,
      .inl (failed no)⟩
    exact .inr (.inl ⟨(src.before i hi).id.trans init.free,fun live => (keep live).symm.trans init.size⟩)

theorem AtReturn.effects (out : AtReturn w e sig b j p ip t c)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (nr : (Checked.Execution.traceWith e sig b j).cpu.GPR[0].toNat = 4)
    (dom : Domain (Checked.Execution.traceWith e sig b j).cpu.external) :
    ProcessView.Files.Delta (Checked.Execution.traceWith e sig b j) c p ∧
      (c.cpu.GPR[0].toInt < 0 ∨ Success (Checked.Execution.traceWith e sig b j) c p) := by
  obtain ⟨changes,value⟩ := out.done dom
  refine ⟨changes.delta nr ent.src.resources.tables.boot.fs (out.pool ent),?_⟩
  simp only [Success,nr]
  exact value

end OpenResult

theorem openApplied (plan : ProcessPath.Plan) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b t) (call : ProcessView.Call pin (traceWith e sig b) p j)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 4)
    (dom : Domain (traceWith e sig b j).cpu.external)
    (app : Applied (traceWith e sig b) j t) :
    ProcessView.Files.Effect (traceWith e sig b) p j t := by
  by_cases cap : Transport.procField ProcessView.link (traceWith e sig b j) p
      ProcessView.link.procFsCapOff = 0
  · exact (deniedApplied hb cov call (by rw [nr]; unfold CheckedNumber; decide) cap app).2
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  have notMkdir : ProcessView.nr (traceWith e sig b) j ≠ 12 :=
    fun eq => absurd (nr.symm.trans eq) (by decide)
  rw [pre] at nr cap dom
  obtain ⟨m,le,applied,ans⟩ := OpenResult.result plan arrivedSource ent issued nr cap app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  obtain ⟨delta,value⟩ := ans.effects ent nr dom
  refine ⟨?_,?_,fun mkdir => (notMkdir mkdir).elim⟩
  · rw [pre,sim.state cov]
    exact delta
  rw [pre,sim.state cov]
  exact value

theorem openEffect (plan : ProcessPath.Plan) (domain : DomainAtCall w e sig b) :
    EffectFor w e sig b 4 := by
  intro p j t hb cov call nr _ app
  exact openApplied plan hb cov call nr (domain hb (cov.mono app.order) call) app

end Kernel.Proofs.Direct.ProcessFiles
