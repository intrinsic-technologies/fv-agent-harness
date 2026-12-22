import Kernel.Proofs.ProcessFilesMkdirPublished
import Kernel.Proofs.ProcessFilesMkdirPath
import Kernel.Proofs.ProcessFilesHandlers

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open ProcessView.Files (Applied AtPath PathAt Success)
open SlotModel.FsRun.Paths.VisitMkdir.Signed (Allocated code_zero)
open SlotModel.FsRun.SysOpen.Effect (CopySemantics)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t : Nat} {ip : Addr}

structure MkdirValue (x c : PlatformState) (i : Fin 16) : Prop where
  result : c.cpu.GPR[0].toInt < 0 ∨ Success x c i
  found : c.cpu.GPR[0] = 0xffffffffffffffef →
    ∀ path, PathAt x i x.cpu.GPR[7].toNat path → ∃ u, AtPath x.cpu.external path u

theorem MkdirAtWith.value (copy : CopySemantics)
    (dom : Domain (Checked.Execution.traceWith e sig b j).cpu.external)
    (nr : (Checked.Execution.traceWith e sig b j).cpu.GPR[0].toNat = 12)
    (out : MkdirAtWith (MkdirLookup (Checked.Execution.traceWith e sig b j) i)
      w e sig b j i ip t c) :
    MkdirValue (Checked.Execution.traceWith e sig b j) c i := by
  obtain ⟨_,_,_,_,h,arr,_,_,_,z,entry,mt,post,lookup,res,v,rel,ret⟩ := out
  rcases ret with ⟨a,early,back⟩ | ⟨missing,failed | ready⟩
  · have val : c.cpu.GPR[0] = a := by
      change (view c).regs[0] = _
      rw [rel.regs,back.value]
    obtain ⟨neg,found⟩ := early.code post.bad post.noExists
    rw [BitVec.msb_eq_toInt,decide_eq_true_eq] at neg
    refine ⟨.inl (by rw [val]; exact neg),?_⟩
    intro code path arg
    obtain ⟨ok,test⟩ := found (val.symm.trans code)
    have bound := (post.success ok).ino
    rw [mt.regs,entry.ino] at bound
    exact presentAtMkdir (lookup ok dom.links arg) bound test
  · obtain ⟨_,a,_,back,neg,ne,_⟩ := failed
    have val : c.cpu.GPR[0] = a := by
      change (view c).regs[0] = _
      rw [rel.regs,back.value]
    rw [BitVec.msb_eq_toInt,decide_eq_true_eq] at neg
    exact ⟨.inl (by rw [val]; exact neg),fun code => (ne (val.symm.trans code)).elim⟩
  obtain ⟨s,p,x,q,prep,par,pos,hi,free,record,clear,names,back⟩ := ready
  have val : c.cpu.GPR[0] = 0 := by
    change (view c).regs[0] = _
    rw [rel.regs,back.value,code_zero hi]
  have allocated : Allocated i (view h).regs (view h).ram z (view c) :=
    ⟨s,p,x,q,v,prep,par,pos,hi,free,record,clear,names,back,rel⟩
  refine ⟨.inr ?_,fun code => absurd (val.symm.trans code) (by decide)⟩
  simp only [Success,nr]
  refine ⟨congrArg BitVec.toNat val,?_⟩
  intro path arg
  exact mkdirPublished copy arr res allocated dom.next
    ((lookup missing.1 dom.links arg).missing missing.2.1)

theorem mkdirApplied (plan : ProcessPath.Plan) (source : ArrivedSource) (copy : CopySemantics)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 12)
    (dom : Domain (traceWith e sig b j).cpu.external)
    (app : Applied (traceWith e sig b) j t) :
    ProcessView.Files.Effect (traceWith e sig b) i j t := by
  by_cases cap : Transport.procField ProcessView.link (traceWith e sig b j) i
      ProcessView.link.procFsCapOff = 0
  · exact (deniedApplied hb cov call (by rw [nr]; unfold CheckedNumber; decide) cap app).2
  have delta := mkdirDelta hb cov call nr app
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  rw [pre] at nr cap dom
  have seen := app.pc
  rw [sim.state cov] at seen
  obtain ⟨m,le,applied,ans⟩ := mkdirResultWith ent issued nr cap
    (mkdirResolveWith plan source ent issued) app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  have value := ans.value copy dom nr
  rw [← pre,← sim.state cov] at value
  exact ⟨delta,value.result,fun _ => value.found⟩

theorem mkdirEffect (plan : ProcessPath.Plan) (source : ArrivedSource) (copy : CopySemantics)
    (domain : DomainAtCall w e sig b) : EffectFor w e sig b 12 := by
  intro p j t hb cov call nr _ app
  exact mkdirApplied plan source copy hb cov call nr (domain hb (cov.mono app.order) call) app

end Kernel.Proofs.Direct.ProcessFiles
