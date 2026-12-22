import Kernel.Proofs.ProcessFilePoolRemoveBody
import Kernel.Proofs.ProcessFilePoolClose
import Kernel.Proofs.ProcessOutRemoveZero

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Paths.Remove (Kind FileStep LiveAtEnd runLive)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {l r t : Nat}

theorem releaseGenerations (cov : CoveredPrefix e sig b l)
    (kept : LiveAtEnd e sig l (traceWith e sig b l) r (traceWith e sig b r)) :
    Generations (traceWith e sig b) l r := by
  intro u active k low high
  have ticks := ((kept u active).traced rfl cov).2.2
  rw [ProcessFiles.generation_read,ProcessFiles.generation_read]
  induction low with
  | refl => rfl
  | @step k lo ih =>
    have same : inoId (traceWith e sig b (k+1)).cpu.external u.val =
        inoId (traceWith e sig b k).cpu.external u.val := by
      have := inodeAddr_bounds u.isLt
      refine Frame.load (ticks k lo high) (a := inodeAddr u.val) (n := 64)
        ⟨by omega,by omega,?_⟩
      intro p left right
      rw [inodeAddr_toNat u.isLt] at left right
      exact .inl ⟨left,by omega⟩
    exact same.trans (ih (by omega))

theorem releaseFinish (cov : CoveredPrefix e sig b l)
    (steps : Span e sig FileStep l (traceWith e sig b l) r (traceWith e sig b r))
    (kept : LiveAtEnd e sig l (traceWith e sig b l) r (traceWith e sig b r))
    (bal : FsRun.Balanced (traceWith e sig b r).cpu.external) (rt : r ≤ t)
    (after : Keeps (traceWith e sig b) r t) (occ : Occupied (traceWith e sig b t)) :
    Keeps (traceWith e sig b) l t := by
  have ticks := (steps.traced rfl cov).2.2
  have path : ReleasePath (traceWith e sig b) l r :=
    ReleaseStep.path fun k lo hi => .files (ticks k lo hi).2
  have lr := steps.fold (fun k _ => l ≤ k) (Nat.le_refl _) fun _ _ _ _ h _ _ => Nat.le.step h
  have desc : Descriptions (traceWith e sig b) l t :=
    Descriptions.extend (path.descriptions lr bal) after lr
  intro fd ob inode held
  exact (releaseGenerations cov kept).finish after lr rt desc occ held

variable [Kernel.Proofs.NetworkConfig]

theorem removeRow (occ : OccupiedAtUser) (schedule : AnswerSchedule) :
    Row (fun r => r = 13 ∨ r = 14) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call num cov part _ fd ob inode held
  obtain ⟨q,nr⟩ : ∃ q : Kind, ProcessView.nr (traceWith e sig b) j = q.number := by
    rcases num with dir | file
    · exact ⟨.rmdir,dir⟩
    · exact ⟨.unlink,file⟩
  obtain ⟨l,jl,hl,before,k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ :=
    entered (num := q.number) ent call nr (by cases q <;> decide) part
  obtain ⟨cost,pos,plan⟩ := runLive ProcessOutside.resolvePrefix ProcessOutside.inodePutIntact
    q ent.src call pre src hist fresh hd mt rd kc hm
  obtain ⟨r,c,lo,hi,body,atC,en,nb,kept⟩ :=
    ProcessSwitch.byUser plan (fun hit => hit.1) rfl (cov.mono hl) hl part.user
  subst c
  have rp := RunGuardCold.Fresh.finishAt ent.src call pre src hist rd kp dk fresh hd mt en
  have after : Keeps (traceWith e sig b) r t :=
    nonblocking schedule ent call (ProcessOutside.Mkdir.wide ent.src call rp) nb (by omega) hi cov part
  exact before.trans (releaseFinish (cov.mono hl) body kept rp.tables.balanced hi after
    (occ ent.here.boot cov part.user)) jl held

end Kernel.Proofs.Direct.ProcessFilePool
