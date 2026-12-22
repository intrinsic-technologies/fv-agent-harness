import Kernel.Proofs.ProcessFilePoolOpenBody
import Kernel.Proofs.ProcessFilePoolMkdir
import Kernel.Proofs.ProcessFilePoolClose
import Kernel.Proofs.ProcessFilesOpenEffectParent
import Kernel.Proofs.ProcessOutRemoveZero

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessView.Files (File Description Inode)
open ProcessOutside.OpenVisit.Pool (Held Both)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {l r t fd : Nat} {ob : Description} {u : Inode}

theorem openHolds (cov : CoveredPrefix e sig b l)
    (kept : Both e sig l (traceWith e sig b l) r (traceWith e sig b r))
    (held : File (traceWith e sig b l) 1 fd ob u)
    (live : Present (traceWith e sig b l) u)
    (after : Keeps (traceWith e sig b) r t) (lr : l ≤ r) (rt : r ≤ t)
    (occ : Occupied (traceWith e sig b t)) :
    Holds (traceWith e sig b) l t fd ob u := by
  have tail := after (Held.last kept.1 held)
  obtain ⟨last,eq⟩ := tail t rt (Nat.le_refl t)
  have present : Present (traceWith e sig b r) u := (occ last).prior eq
  have rows := ((kept.1 held).traced rfl cov).2.2
  have gen := ((kept.2 u live present).traced rfl cov).2.2
  apply Holds.trans _ tail lr
  intro k lo hi
  induction lo with
  | refl => exact ⟨held,rfl⟩
  | @step j low ih => exact ⟨rows j low hi,Eq.trans (gen j low hi) (ih (by omega)).2⟩

variable [Kernel.Proofs.NetworkConfig]

theorem openRow (occ : OccupiedAtUser) (schedule : AnswerSchedule) : Row (fun r => r = 4) := by
  apply checkedRow (number := fun n => n = 4) schedule ProcessOutside.denyPlan
    (fun n eq => by subst n; unfold ProcessFiles.CheckedNumber; decide)
  unfold AllowedRow
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part _ cap fd ob u held
  obtain ⟨l,jl,hl,before,k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ :=
    entered (num := 4) ent call nr (by decide) part
  have live := presentAfterEntry occ ent before jl held
  have allowed := SlotModel.FsRun.FamilyFiles.allowedEntry ent.src src fresh hd mt cap
  obtain ⟨cost,pos,run⟩ := ProcessOutside.OpenVisit.Pool.body ProcessOutside.resolvePrefix
    ProcessOutside.clearFrames ProcessOutside.inodePutIntact SlotModel.FsRun.SysOpen.Effect.parentPermission
    ent.src call nr pre src hist fresh hd mt allowed rd kc hm
  obtain ⟨r,c,lo,hi,_,atC,⟨en,ch,fixed,nb⟩,kept⟩ :=
    ProcessSwitch.byUser run (fun hit => hit) rfl (cov.mono hl) hl part.user
  subst c
  have rp := RunGuardCold.Fresh.finishAtW ent.src call pre src hist rd kp dk fresh hd mt en ch fixed
  have after : Keeps (traceWith e sig b) r t :=
    nonblocking schedule ent call rp nb (by omega) hi cov part
  exact (before held).trans (openHolds (cov.mono hl) kept
    (before held l jl (Nat.le_refl l)).1 live after (by omega) hi (occ ent.here.boot cov part.user)) jl

end Kernel.Proofs.Direct.ProcessFilePool
