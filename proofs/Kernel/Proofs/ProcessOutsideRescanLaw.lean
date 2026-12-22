import Kernel.Proofs.ProcessOutsideRescanSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192

def ReleaseLaw (R : Relation) : Prop :=
  ∀ {w e sig b i l j}, Booted pin w e b →
    let s := traceWith e sig b
    l ≤ j → SlotModel.ReleaseVisit w e sig i i 0x123ff00 0x200dc1 l (s l) j (s j) →
    Release.Along s l j → R s l j

variable {R : Relation} {s : TraceStates} {k l j : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem PositionSpan.trans (left : PositionSpan s k l) (right : PositionSpan s l j) :
    PositionSpan s k j := by
  intro u lo hi
  rcases Nat.lt_or_ge u l with h | h
  · exact left u lo h
  exact right u h hi

theorem PositionSpan.applyLaw (ticks : PositionSpan s k j) (le : k ≤ j)
    (rules : RowRelation R) (law : PositionLaw R) : R s k j := by
  induction le with
  | refl => exact rules.refl _ _
  | @step j hj ih =>
    exact rules.trans hj (Nat.le_succ _) (ih fun u lo hi => ticks u lo (by omega))
      (law (ticks j hj (Nat.lt_succ_self _)))

theorem Rescan.cut {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {i : Fin 16} {t : Nat}
    (h : Rescan w e sig b i k x t)
    (rules : RowRelation R) (law : PositionLaw R) (release : ReleaseLaw R) :
    RestartCutOf R w e sig b k t := by
  obtain ⟨d,y,lo,hi,scan,entry,_,l,j,kl,lj,jd,left,visit,along,right⟩ := h
  refine .inr ⟨d,y,lo,hi,?_,scan,entry⟩
  have mid := release scan.boot lj visit along
  exact rules.trans kl (Nat.le_trans lj jd) (left.applyLaw kl rules law)
    (rules.trans lj jd mid (right.applyLaw jd rules law))

theorem RejectByUser.cuts (h : RejectByUser)
    (rules : RowRelation R) (law : PositionLaw R) (release : ReleaseLaw R) :
    RejectCutsOf R (fun s t => (s t).cpu.CPL = 3) := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ p bad cov le away user
    exact (h.ordinary p bad cov le away user).cut rules law release
  intro _ _ _ _ _ _ _ _ _ _ _ p scan allowed run bad cov le away user
  exact (h.fault p scan allowed run bad cov le away user).cut rules law release

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
