import Kernel.Proofs.ProcessFilesRenameDelta
import Kernel.Proofs.ProcessFilesRenameEvidence
import Kernel.Proofs.ProcessFilesRenameSource

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open ProcessView.Files (Inode AtPath)
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

section CheckedTrace
open Kernel.Proofs.Checked.Execution

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j n t : Nat} {ip : Addr}

theorem RenameAt.value (out : RenameAt w e sig b j i ip t c)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (issued : IssuedCall w e sig b j i n ip)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 15)
    (uniq : ProcessPath.Unique) (dom : Domain (traceWith e sig b j).cpu.external) :
    c.cpu.GPR[0].toInt < 0 ∨ ProcessView.Files.Success (traceWith e sig b j) c i := by
  obtain ⟨_,_,_,_,h,arr,_,_,a,_,steps,call,mt,y,q,post,old,rel,result⟩ := out
  have neg (err : q.regs[0].toInt < 0) : c.cpu.GPR[0].toInt < 0 := by
    change (view c).regs[0].toInt < 0
    rw [rel.regs]
    exact err
  rcases result with fail | ⟨ok,_,_,_,d,_,z,lookup,_,between,new,mt₂,post₂,both,ret⟩
  · rcases fail.2 with error | success
    · exact .inl (neg error.1)
    exact success.2.elim
  rcases ret.2 with error | ⟨zero,ok₂,edit⟩
  · exact .inl (neg error.1)
  right
  simp only [ProcessView.Files.Success,nr]
  have ax : c.cpu.GPR[0] = 0 := by
    change (view c).regs[0] = 0
    rw [rel.regs]
    exact zero
  refine ⟨congrArg BitVec.toNat ax,?_⟩
  intro src dst given₁ given₂
  have oldSource : ProcessPath.Source (traceWith e sig b j) a i
      (traceWith e sig b j).cpu.GPR[7].toNat :=
    arrivedSource ent issued arr steps (renameScratch call mt)
  have newSource : ProcessPath.Source (traceWith e sig b j) d i
      (traceWith e sig b j).cpu.GPR[6].toNat :=
    renameNewSource ent issued arr steps lookup between old new mt₂
  have arg₁ : (view a).regs[6].toNat = (traceWith e sig b j).cpu.GPR[7].toNat := by
    rw [mt.regs,call.user,arr.scalar.fd]
  have arg₂ : (view d).regs[6].toNat = (traceWith e sig b j).cpu.GPR[6].toNat := by
    rw [mt₂.regs,new.user,arr.scalar.buf]
  have first : ∀ u : Inode, u.val = (memLoad z.ram 0x123fee4 32).toNat →
      AtPath (traceWith e sig b j).cpu.external src u := by
    intro u index
    apply (post.lookup ok oldSource arg₁ dom.links given₁).present
    rw [mt.regs,call.ino,← renameOldWord (y := y) new mt₂ post₂.toPost]
    exact index
  have second := post₂.lookup ok₂ newSource arg₂ dom.links given₂
  rw [mt₂.regs,new.dir,new.ino,new.name] at second
  have before := arr.renameTable.trans (scratchTable both.frame)
  have after : Frame (Window 0x222ae0 0x206800) q.ram c.cpu.external :=
    rel.mem.mono fun _ hp => inodeInput hp
  rw [← renameUid arr both]
  exact edit.paths before after both.old first second uniq dom.siblings

end CheckedTrace

open Kernel.Spec.Execution

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}

theorem renameEffect (plan : ProcessPath.Plan) (uniq : ProcessPath.Unique)
    (domain : DomainAtCall w e sig b) : EffectFor w e sig b 15 := by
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
  obtain ⟨m,le,applied,ans⟩ := renameResult plan ent issued nr cap app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  have delta := ans.delta ent
  have value := ans.value ent issued nr uniq dom
  rw [← pre,← sim.state cov] at delta value
  exact ⟨delta,value,fun mkdir => (notMkdir mkdir).elim⟩

theorem renameHandler (plan : ProcessPath.Plan) (uniq : ProcessPath.Unique)
    (domain : DomainAtCall w e sig b) : RenameContract w e sig b :=
  ⟨renameEffect plan uniq domain,renameWords⟩

end Kernel.Proofs.Direct.ProcessFiles
