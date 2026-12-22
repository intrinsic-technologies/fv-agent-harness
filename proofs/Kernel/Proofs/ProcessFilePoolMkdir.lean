import Kernel.Proofs.ProcessFilePoolMkdirLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem mkdirRow (occ : OccupiedAtUser) (schedule : AnswerSchedule) : Row (fun r => r = 12) := by
  apply checkedRow (number := fun n => n = 12) schedule ProcessOutside.denyPlan
    (fun n eq => by subst n; unfold ProcessFiles.CheckedNumber; decide)
  unfold AllowedRow
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part _ cap fd ob u held
  obtain ⟨l,jl,hl,before,k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ :=
    entered (num := 12) ent call nr (by decide) part
  have live := presentAfterEntry occ ent before jl held
  have allowed := SlotModel.FsRun.FamilyFiles.allowedEntry ent.src src fresh hd mt cap
  obtain ⟨cost,run⟩ := ProcessOutside.Mkdir.Pool.body ProcessOutside.clearFrames
    ProcessOutside.resolvePrefix ent.src call pre src hist fresh hd mt allowed rd kc hm
  obtain ⟨r,c,lo,hi,body,atC,en,nb,kept⟩ :=
    ProcessSwitch.byUser run (fun hit => (walkFiles rd.world hit.2).1) rfl (cov.mono hl) hl part.user
  subst c
  have rp := RunGuardCold.Fresh.finishAt ent.src call pre src hist rd kp dk fresh hd mt en
  have mid := walkHolds rd.world (cov.mono hl)
    (body.map (fun _ _ _ _ _ hit => hit.2)) rp.tables.balanced
    (before held l jl (Nat.le_refl l)).1 (kept u live)
  have after : Keeps (traceWith e sig b) r t :=
    nonblocking schedule ent call (ProcessOutside.Mkdir.wide ent.src call rp) nb (by omega) hi cov part
  exact (before held).trans (mid.trans (after (mid r (by omega) (Nat.le_refl r)).1) (by omega)) jl

end Kernel.Proofs.Direct.ProcessFilePool
