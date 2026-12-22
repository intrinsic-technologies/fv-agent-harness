import Kernel.Proofs.ProcessFileStatDelta
import Kernel.Proofs.ProcessFileStatWords
import Kernel.Proofs.ProcessFilesDomain
import Kernel.Proofs.ProcessFileRegular

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Applied Inode Path AtPath mode generation size)
open SlotModel.FsRun.FamilyFiles.StatData (indexOf SizeCorrect)
open StatRecord (header record_eq)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t : Nat} {ip : Addr}

private theorem located {m : Ram} {path : Path} {u : Inode} (found : AtPath m path u) :
    u = 0 ∨ generation m u ≠ 0 := by
  cases found with
  | root => exact .inl rfl
  | child _ _ _ nz _ _ _ => exact .inr nz

private theorem statSizeCorrect {m n : Ram} (same : MetaAgree m n) (u : Inode)
    (empty : mode m u &&& 0o170000 = 0o40000 → size m u = 0) : SizeCorrect n u.val := by
  intro dir
  unfold SlotModel.FsRun.Resolve.curIsDir at dir
  rw [← same.mode u.isLt] at dir
  have bits := congrArg BitVec.toNat dir
  rw [BitVec.toNat_and] at bits
  have zero := empty (by rw [mode_read]; exact bits)
  rw [size_read,same.size u.isLt] at zero
  exact BitVec.eq_of_toNat_eq zero

private theorem statRecordEq {m n : Ram} (same : MetaAgree m n) (u : Inode) :
    StatRecord.record m u.val = StatRecord.record n u.val := by
  unfold StatRecord.record header
  rw [same.id u.isLt,same.mode u.isLt,same.uid u.isLt,same.size u.isLt]

variable [Kernel.Proofs.NetworkConfig]

theorem StatVisit.value
    (out : StatVisit (SlotModel.FsRun.FamilyFiles.StatData.Lookup (Checked.Execution.traceWith e sig b j) i)
      w e sig b j i ip t c)
    (nr : (Checked.Execution.traceWith e sig b j).cpu.GPR[0].toNat = 8)
    (dirs : let m := (Checked.Execution.traceWith e sig b j).cpu.external
            ∀ u, (u = 0 ∨ generation m u ≠ 0) → mode m u &&& 0o170000 = 0o40000 → size m u = 0) :
    c.cpu.GPR[0].toInt < 0 ∨ ProcessView.Files.Success (Checked.Execution.traceWith e sig b j) c i := by
  obtain ⟨_,_,h,arr,_,a,initial,lookup,_,answer⟩ := out
  rcases answer with neg | ⟨zero,⟨ok,hi⟩,delivered⟩
  · exact .inl neg
  right
  simp only [ProcessView.Files.Success,nr]
  refine ⟨congrArg BitVec.toNat zero,?_⟩
  intro path given
  let u : Inode := ⟨indexOf a,hi⟩
  have found := lookup ok u rfl path given
  refine ⟨u,found,?_⟩
  have same := statMeta (c := a) arr initial
  have correct := statSizeCorrect same u (dirs u (located found))
  have bytes : ProcessView.BytesAt c i (view h).regs[2].toNat (StatRecord.record a.cpu.external u.val) :=
    delivered correct
  rw [arr.scalar.buf,← statRecordEq same u,record_eq] at bytes
  exact bytes

theorem statApplied (plan : ProcessPath.Plan) (source : ArrivedSource) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b t) (call : ProcessView.Call pin (traceWith e sig b) i j)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 8)
    (links : ProcessPath.Links (traceWith e sig b j).cpu.external)
    (dirs : let m := (traceWith e sig b j).cpu.external
            ∀ u, (u = 0 ∨ generation m u ≠ 0) → mode m u &&& 0o170000 = 0o40000 → size m u = 0)
    (app : Applied (traceWith e sig b) j t) :
    ProcessView.Files.Effect (traceWith e sig b) i j t := by
  by_cases cap : Transport.procField ProcessView.link (traceWith e sig b j) i
      ProcessView.link.procFsCapOff = 0
  · exact (deniedApplied hb cov call (by rw [nr]; unfold CheckedNumber; decide) cap app).2
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  have notMkdir : ProcessView.nr (traceWith e sig b) j ≠ 12 :=
    fun eq => absurd (nr.symm.trans eq) (by decide)
  rw [pre] at nr cap links dirs
  obtain ⟨m,le,applied,ans⟩ := statVisitResult ent issued nr cap (statLookup plan source ent issued links)
    app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  refine ⟨?_,?_,fun mkdir => (notMkdir mkdir).elim⟩
  · rw [pre,sim.state cov]
    exact ans.delta ent
  rw [pre,sim.state cov]
  exact ans.value nr dirs

theorem statEffectFor (plan : ProcessPath.Plan) (source : ArrivedSource)
    (links : LinksAtCall w e sig b) (dirs : DirectorySizeAtCall w e sig b) :
    EffectFor w e sig b 8 := by
  intro i j t hb cov call nr _ app
  exact statApplied plan source hb cov call nr (links hb (cov.mono app.order) call)
    (dirs hb (cov.mono app.order) call) app

theorem statHandler (plan : ProcessPath.Plan) (source : ArrivedSource)
    (links : LinksAtCall w e sig b) (dirs : DirectorySizeAtCall w e sig b) :
    StatHandler w e sig b :=
  ⟨statEffectFor plan source links dirs,statWordsFor⟩

end Kernel.Proofs.Direct.ProcessFiles
