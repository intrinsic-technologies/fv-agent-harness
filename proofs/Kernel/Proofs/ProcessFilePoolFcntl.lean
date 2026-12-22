import Kernel.Proofs.ProcessFilePoolFcntlBody
import Kernel.Proofs.ProcessFilePoolRouted
import Kernel.Proofs.ProcessFilePoolDescriptorPlan

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Fcntl.Quiet.VisitBody.Pool (bodyPlanKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

private theorem fcntlKeeps {s : TraceStates} {l m : Nat} (lm : l ≤ m)
    (balanced : FsRun.Balanced (s m).cpu.external)
    (ticks : ∀ k, l ≤ k → k < m → ReleaseStep (s k).cpu.external (s (k+1)).cpu.external ∧
      Frame FsRun.Metadata (s k).cpu.external (s (k+1)).cpu.external) :
    Keeps s l m := by
  have path : ReleasePath s l m := ReleaseStep.path fun k lo hi => (ticks k lo hi).1
  intro fd ob u held q lo hi
  refine ⟨path.descriptions lm balanced held q lo hi,?_⟩
  rw [ProcessFiles.generation_read,ProcessFiles.generation_read]
  induction lo with
  | refl => rfl
  | @step k low ih =>
    have same : inoId (s (k+1)).cpu.external u.val = inoId (s k).cpu.external u.val := by
      have := inodeAddr_bounds u.isLt
      refine (ticks k low hi).2.load (a := inodeAddr u.val) (n := 64) ⟨by omega,by omega,?_⟩
      intro p lower upper
      exact .inr ⟨by omega,by omega⟩
    exact same.trans (ih (by omega))

theorem fcntlRow [Kernel.Proofs.NetworkConfig] (schedule : AnswerSchedule) : Row (fun r => r = 29) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part allowed fd ob inode held
  have peer : i ≠ 1 := fun eq => allowed eq (by rw [nr]; decide)
  obtain ⟨l,jl,hl,before,_,k,a,pre,src,hist,sel,kp,dk,x,y,fresh,hd,mt⟩ :=
    routed (num := 29) call nr (by decide) part
  change (regRax (traceWith e sig b j).cpu).toNat = 29 at nr
  have raw : regRax (traceWith e sig b j).cpu = 29 := BitVec.eq_of_toNat_eq nr
  obtain ⟨_,plan⟩ := bodyPlanKeep peer call ent.src pre src hist sel kp dk fresh hd mt raw
  obtain ⟨m,c,lo,hi,path,atC,⟨r,post,res,_,_⟩,_⟩ :=
    ProcessSwitch.byUser plan (fun hit => hit.1) rfl (cov.mono hl) hl part.user
  subst c
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have pick : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 m (traceWith e sig b m) :=
    ⟨ent.here,ent.src,chk,call,post⟩
  have ready := pick.ready (by decide) res
  obtain ⟨_,_,ticks⟩ := path.traced rfl (cov.mono hl)
  have mid : Keeps (traceWith e sig b) l m :=
    fcntlKeeps (by omega) ready.resources.tables.balanced fun k a c => (ticks k a c).2
  have after : Keeps (traceWith e sig b) m t :=
    schedule ent ⟨r,ready⟩ rfl cov (by omega) hi
      (fun k low high => part.quiet k (by omega) high) part.user
      (fun k low high => part.live k (by omega) high)
  exact before.trans (Keeps.trans mid after (by omega)) jl held

end Kernel.Proofs.Direct.ProcessFilePool
