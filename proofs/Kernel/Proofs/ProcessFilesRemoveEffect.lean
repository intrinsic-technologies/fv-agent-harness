import Kernel.Proofs.ProcessFilesRemoveResult
import Kernel.Proofs.ProcessFilesRemoveEvidence
import Kernel.Proofs.ProcessFilesRemoveWords
import Kernel.Proofs.ProcessFilesDomain

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open ProcessView.Files (Delta Inode AtPath)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.Paths.Remove (inoWord)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

section CheckedTrace
open Kernel.Proofs.Checked.Execution

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j n t : Nat} {ip : Addr}

theorem RemoveAt.pool (out : RemoveAt w e sig b j i ip t c)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i) :
    Frame c6iMetalLayout.ramfsPool.contains (traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,h,arr,path,_⟩ := out
  have world := ent.here.boot.1
  have initial : Frame c6iMetalLayout.ramfsPool.contains
      (traceWith e sig b j).cpu.external (traceWith e sig b (j+1)).cpu.external :=
    ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp)))
  refine initial.trans (arr.pool.trans ?_)
  exact path.fold (fun _ x => Frame c6iMetalLayout.ramfsPool.contains h.cpu.external x.cpu.external)
    (.refl _) fun _ _ _ _ prev _ hit => prev.trans (pathPool world hit.1)

theorem RemoveAt.effect (out : RemoveAt w e sig b j i ip t c)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (issued : IssuedCall w e sig b j i n ip)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 14)
    (uniq : ProcessPath.Unique)
    (links : ProcessPath.Links (traceWith e sig b j).cpu.external)
    (siblings : ProcessPath.Siblings (traceWith e sig b j).cpu.external) :
    Delta (traceWith e sig b j) c i ∧
      (c.cpu.GPR[0].toInt < 0 ∨ ProcessView.Files.Success (traceWith e sig b j) c i) := by
  have pool := out.pool ent
  have fs := ent.src.resources.tables.boot.fs
  obtain ⟨_,_,_,_,h,arr,_,_,a,_,steps,call,va,mt,z,post,resolved,y,rel,result⟩ := out
  have first := removeTable arr call mt post
  have last : Frame (Window 0x222ae0 0x206800) y.ram c.cpu.external :=
    rel.mem.mono fun _ hp => inodeInput hp
  rcases result with ⟨code,neg,back⟩ | ⟨ok,edit⟩
  · rw [back.ram] at last
    refine ⟨(Survive.of_frame (first.trans last)).delta fs pool,.inl ?_⟩
    change (view c).regs[0].toInt < 0
    rw [rel.regs,back.value]
    rwa [BitVec.msb_eq_toInt,decide_eq_true_eq] at neg
  have rm := (Removed.ofEdit edit ok.lo ok.hi).frame ok.hi first last
  refine ⟨rm.delta fs pool,.inr ?_⟩
  simp only [ProcessView.Files.Success,nr]
  have zero : c.cpu.GPR[0] = 0 := by
    change (view c).regs[0] = 0
    rw [rel.regs,edit.2.1]
  refine ⟨congrArg BitVec.toNat zero,?_⟩
  intro path given
  let u : Inode := ⟨(inoWord z.ram).toNat,ok.hi⟩
  have source : ProcessPath.Source (traceWith e sig b j) a i
      (traceWith e sig b j).cpu.GPR[7].toNat :=
    arrivedSource ent issued arr steps (removeScratch (h := h) call mt)
  have arg : (view a).regs[6].toNat = (traceWith e sig b j).cpu.GPR[7].toNat := by
    rw [mt.regs,va,arr.scalar.fd]
  have old : AtPath (traceWith e sig b j).cpu.external path u := by
    apply (post.lookup ok.success source arg links given).present
    rw [mt.regs,call.ino] <;> rfl
  refine ⟨?_,⟨u,old⟩,Removed.missing (u := u) rm ok.lo uniq siblings old⟩
  rw [← removeUid arr resolved]
  exact removeAccess (u := u) first resolved ok rfl uniq siblings old

end CheckedTrace

open Kernel.Spec.Execution

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState}

theorem removeEffect (plan : ProcessPath.Plan) (uniq : ProcessPath.Unique)
    (domain : DomainAtCall w e sig b) :
    EffectFor w e sig b 14 := by
  intro i j t hb cov call nr _ app
  by_cases cap : Transport.procField ProcessView.link (traceWith e sig b j) i
      ProcessView.link.procFsCapOff = 0
  · exact (deniedApplied hb cov call (by rw [nr]; unfold CheckedNumber; decide) cap app).2
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have dom := domain hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  have notMkdir : ProcessView.nr (traceWith e sig b) j ≠ 12 :=
    fun eq => absurd (nr.symm.trans eq) (by decide)
  rw [pre] at nr cap dom
  obtain ⟨m,le,applied,ans⟩ := removeResult plan ent issued nr cap app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  have effect := ans.effect ent issued nr uniq dom.links dom.siblings
  rw [← pre,← sim.state cov] at effect
  exact ⟨effect.1,effect.2,fun mkdir => (notMkdir mkdir).elim⟩

theorem removeHandler (plan : ProcessPath.Plan) (uniq : ProcessPath.Unique)
    (domain : DomainAtCall w e sig b) :
    RemoveHandler w e sig b :=
  ⟨removeEffect plan uniq domain,removeWords⟩

end Kernel.Proofs.Direct.ProcessFiles
