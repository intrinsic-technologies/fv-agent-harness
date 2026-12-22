import Kernel.Proofs.ProcessOutScheduleFaultReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {R : Relation} {T : Target}

theorem choicePositions (install : InstallCutOf R) : ChoicePositionLaw R T := by
  intro rules tables reject w e sig b u ret k x i t p run pick cov le away target
  rcases install p run pick le with done | ⟨l,y,kl,lt,head,landing⟩
  · exact .inl done
  have later : Away e sig b l t := fun r hr => away r (by omega)
  have bound := Nat.le_of_lt lt
  suffices RestartCutOf R w e sig b l t by
    rcases this with done | ⟨d,z,ld,dt,fr,wait,entry⟩
    · exact .inl (rules.trans (Nat.le_of_lt kl) bound head done)
    exact .inr ⟨d,z,by omega,dt,rules.trans (Nat.le_of_lt kl) (Nat.le_of_lt ld)
      head fr,wait,entry⟩
  rcases landing with ready | ⟨m,z,point,scan,allowed,word,current,status⟩
  · rcases ordinaryLanding rules tables ready bound later with done | bad
    · exact .inl done
    exact reject.ordinary ready bad cov bound later target
  rcases faultLanding rules tables point scan allowed current status bound later with done | bad
  · exact .inl done
  exact reject.fault point scan allowed word bad cov bound later target

theorem choiceTables (law : ChoicePoolLaw R T) : ChoiceLaw R T :=
  fun rules tables reject => law rules (tablePool tables) reject

theorem choiceBetween (law : ChoiceLaw Between (fun _ _ => True)) (reject : RejectCuts) :
    ChoiceCut := by
  intro w e sig b u ret k x i t p run pick cov le away
  exact law betweenRelation betweenTable (rejectOf reject) p run pick cov le away trivial

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
