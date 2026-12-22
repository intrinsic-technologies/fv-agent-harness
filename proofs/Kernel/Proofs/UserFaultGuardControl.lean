import Kernel.Proofs.UserFaultGuardRoute
import Kernel.Proofs.SlotModelTrapGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.Journal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c d : PlatformState} {o r : StepObs} {z : Bool} {Q : View → Prop}

theorem control (cur : Trap.GuardCursor Keep w e a Q n k b) (more : n ≠ 0) :
    RunControl b := by
  obtain ⟨h,_,_,_,_,_,x,proof,mt⟩ := cur
  refine ⟨fun _ => ?_,h.masked⟩
  cases proof with
  | done => exact (more rfl).elim
  | @issue _ _ _ pc _ site hpc _ _ _ =>
    have eq : b.cpu.RIP = pc := mt.pc.trans hpc
    rw [eq]
    exact site.bytes.1

theorem mid (p : Trap.Pause z w e sig k b d c o r) : RunControl d := by
  refine ⟨?_,?_⟩
  · intro _
    rw [p.trip.delivery.rip]
    exact ⟨by decide,by decide⟩
  · have eq := SlotModel.stepCpu p.trip.enter (RunNmi.uniform_enter p.prepared).1
    exact (congrArg interruptFlag eq).trans (RunNmi.enter_masked e _)

theorem normal (stable : ∀ p, Keep p → Resume.StableByte w p) :
    Resume.Normal e sig (fun j x y obs => Trap.Guarded Keep w e sig j x y obs ∧ RunControl x)
      (Resume.Eligible sig) (Trap.GuardCursor Keep w e a Q) (fun n m => n = m+1)
      (fun n => n = 0) := by
  intro n j x cur more clear
  obtain ⟨m,y,obs,dec,edge,step,post,carry⟩ := Trap.guardNormal (sig := sig) stable cur more clear
  exact ⟨m,y,obs,dec,edge,⟨step,control cur more⟩,post,carry⟩

theorem pauses (handler : Trap.Handler w e sig) (stable : ∀ p, Keep p → Resume.StableByte w p) :
    Resume.Pauses e sig (fun j x y obs => Trap.Guarded Keep w e sig j x y obs ∧ RunControl x)
      (Resume.Eligible sig) (Trap.GuardCursor Keep w e a Q) (fun n => n = 0) := by
  intro n j x cur more go
  have before := control cur more
  obtain ⟨h,back,seg,keep,data,cache,y,proof,mt⟩ := cur
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg (before.text h.core.priv) go
  refine ⟨_,c,p.trip.detour ?_ ?_,
    ⟨p.ready,p.backing back,p.segments,keep.trans p.kept,data.trans p.data,cache.trans p.caches,
      y,proof,mt.trans p.matchesView.ordinary⟩,p.consumes⟩
  · exact ⟨(Trap.Interruption.enter p).guarded stable,before⟩
  · exact ⟨(Trap.Interruption.leave p).guarded stable,mid p⟩

theorem followControl (he : EnvValid c6iMetalLayout e) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : Trap.Segments a)
    (proof : Block n (view a) Q) :
    Resume.PlanCost e sig (fun j x y obs => Trap.Guarded Keep w e sig j x y obs ∧ RunControl x)
      n k a (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧
        Kept a c ∧ DataKept a c ∧ Trap.Caches a c ∧ ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have stable : ∀ p, Keep p → Resume.StableByte w p := by
    intro p hp
    apply Trap.Inputs.stable h.world
    rcases hp with main | ist
    · exact .inl (SysTransition.protectedInput p main)
    · exact .inr ist
  have start : Trap.GuardCursor Keep w e a Q n k a :=
    ⟨h,back,seg,.refl _,.refl _,.refl _,_,proof,.refl _⟩
  refine .segment (Inv := Trap.GuardCursor Keep w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (normal stable)
    (pauses (Trap.handler he) stable) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,bc,_,keep,data,cache,y,fin,my⟩
  cases fin with
  | done out => exact ⟨post,bc,keep,data,cache,y,out,my⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.Journal
