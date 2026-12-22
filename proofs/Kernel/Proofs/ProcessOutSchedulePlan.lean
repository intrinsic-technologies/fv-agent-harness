import Kernel.Proofs.ProcessOutScheduleCuts
import Kernel.Proofs.ProcessSwitchAdvance
import Kernel.Proofs.ScheduleRunParkDispatchCut

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open RunGuardCold ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l m t : Nat} {P : Check} {R : Resume.Post}
  {v : Fin 16} {u : Option (Fin 16)} {o : StepObs}

theorem throughPlan (plan : Resume.PlanCost e sig P m k x R)
    (step : ∀ {j a c obs}, Edge e sig j a c obs → P j a c obs →
      Update a.cpu.external c.cpu.external)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (le : k ≤ t) :
    Between (traceWith e sig b) k t ∨
      ∃ l y, k + m ≤ l ∧ l < t ∧ Between (traceWith e sig b) k l ∧
        Span e sig P k x l y ∧ traceWith e sig b l = y ∧ R l y := by
  have cut {l y} (path : Span e sig P k x l y) : Between (traceWith e sig b) k l := by
    unfold Between
    rw [actual,(path.traced actual cov).2.1]
    exact path.fold (fun _ c => Update x.cpu.external c.cpu.external)
      ⟨fun _ _ _ _ _ => rfl,id⟩ (fun _ _ _ _ prev edge tick => prev.trans (step edge tick))
  rcases plan.history.toPrefix t le with ⟨l,y,path,hi,_,lo,out⟩ | ⟨y,path⟩
  · rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact .inl (cut path)
    exact .inr ⟨l,y,lo,lt,cut path,path,(path.traced actual cov).2.1,out⟩
  exact .inl (cut path)

theorem inodeUpdate {a c : Ram}
    (fr : Frame (Window 0x222ae0 0x206800) a c) : Update a c := by
  apply Update.of_agree
  apply MetaAgree.of_agreeOn (reads := [inodesRegion]) _ (by simp)
  intro r hr j hj
  obtain rfl := List.mem_singleton.mp hr
  symm
  apply fr
  simp only [inodesRegion] at hj ⊢
  unfold Window
  rw [addr_nat (by omega)]
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem scanUpdate (hw : valid w) (hit : ParkScanTick w e sig u k x y o) :
    Update x.cpu.external y.cpu.external := by
  apply inodeUpdate
  apply (hit.frame hw).mono
  intro p hp
  right
  unfold Window at hp
  omega

theorem advanceUpdate (hw : valid w) (hit : ParkAdvanceTick v w e sig k x y o) :
    Update x.cpu.external y.cpu.external := by
  rcases hit with ⟨_,scan⟩ | wake
  · exact scanUpdate hw scan
  apply inodeUpdate
  apply (ParkWake.tables wake.outside).mono
  intro p hp
  unfold Window at hp
  exact .inl (.inr (by omega))

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
