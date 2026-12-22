import Kernel.Proofs.UserFaultGuardControl
import Kernel.Proofs.SlotModelRetryRule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b : PlatformState} {P : Addr → Prop} {Q : View → Prop} {i : Fin 16} {sp : Addr}

def ControlStep (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun j x y obs => Trap.Guarded P w e sig j x y obs ∧ RunControl x

abbrev RetryControl (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  ControlStep RetryBytes w e sig

theorem guardControl (cur : Trap.GuardCursor P w e a Q n k b) (more : n ≠ 0) :
    RunControl b := by
  obtain ⟨h,_,_,_,_,_,x,proof,mt⟩ := cur
  refine ⟨fun _ => ?_,h.masked⟩
  cases proof with
  | done => exact (more rfl).elim
  | @issue _ _ _ pc _ site hpc _ _ _ =>
    have eq : b.cpu.RIP = pc := mt.pc.trans hpc
    rw [eq]
    exact site.bytes.1

theorem guardControlNormal (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.Normal e sig (ControlStep P w e sig)
      (Resume.Eligible sig) (Trap.GuardCursor P w e a Q) (fun n m => n = m+1)
      (fun n => n = 0) := by
  intro n j x cur more clear
  obtain ⟨m,y,obs,dec,edge,step,post,carry⟩ := Trap.guardNormal (sig := sig) stable cur more clear
  exact ⟨m,y,obs,dec,edge,⟨step,guardControl cur more⟩,post,carry⟩

theorem guardControlPauses (handler : Trap.Handler w e sig)
    (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.Pauses e sig (ControlStep P w e sig)
      (Resume.Eligible sig) (Trap.GuardCursor P w e a Q) (fun n => n = 0) := by
  intro n j x cur more go
  have before := guardControl cur more
  obtain ⟨h,back,seg,keep,data,cache,y,proof,mt⟩ := cur
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg (before.text h.core.priv) go
  refine ⟨_,c,p.trip.detour ?_ ?_,
    ⟨p.ready,p.backing back,p.segments,keep.trans p.kept,data.trans p.data,cache.trans p.caches,
      y,proof,mt.trans p.matchesView.ordinary⟩,p.consumes⟩
  · exact ⟨(Trap.Interruption.enter p).guarded stable,before⟩
  · exact ⟨(Trap.Interruption.leave p).guarded stable,FaultDispatch.Journal.mid p⟩

theorem followControl {x : View} (handler : Trap.Handler w e sig) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : Trap.Segments a)
    (stable : ∀ p, P p → Resume.StableByte w p)
    (proof : AvoidCert P SlotModel.Site n x Q) (mt : Direct.Matches x (view a)) :
    Resume.PlanCost e sig (ControlStep P w e sig) n k a (fun _ c =>
      Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ Kept a c ∧
        DataKept a c ∧ Trap.Caches a c ∧ ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have start : Trap.GuardCursor P w e a Q n k a := ⟨h,back,seg,.refl _,.refl _,.refl _,x,proof,mt⟩
  refine .segment (Inv := Trap.GuardCursor P w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (guardControlNormal stable)
    (guardControlPauses handler stable) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,bc,sc,keep,data,cache,y,fin,my⟩
  cases fin with
  | done out => exact ⟨post,bc,sc,keep,data,cache,y,out,my⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
