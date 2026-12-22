import Kernel.Proofs.ScheduleRunParkLoadTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

open NetRun.DenialVisit (AnswerFrom Transfer AtCut PhysicalPlan PhysicalTick Scanned)
open Assembly.Slice (ScanStop ParkStop)
open SlotModel.Schedule (stateWord AtPop roundSlot LoadSite)
open SlotModel.SysTransition (slotNum procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a base : PlatformState} {start k j l m first n : Nat} {ret : Addr}
  {u : Option (Fin 16)} {idle flag : Bool} {v : Fin 16} {V Z : Resume.Post}

theorem parkContinue (cut : AtCut H w e sig b start k x)
    (seen : ∃ t ≤ k, (traceWith e sig b t).cpu.CPL = 3)
    (head : PhysicalPlan H w e sig b Z k x)
    (next : ∀ {l y}, AtCut H w e sig b start l y → k ≤ l → Z l y →
      ∃ d, Resume.PlanCost e sig (PhysicalTick H w e sig b) d l y V) :
    PhysicalPlan H w e sig b V k x := by
  obtain ⟨c,pos,path⟩ := head
  suffices ∃ d, Resume.PlanCost e sig (PhysicalTick H w e sig b) (c+d) k x V by
    obtain ⟨d,plan⟩ := this
    exact ⟨_,by omega,plan⟩
  apply Cost.bindVariable path.history
  rintro l y ⟨hist,len,out⟩
  exact next (cut.advanceSeen seen hist) (by omega) out

end Kernel.Proofs.Direct.RunGuardCold
