import Kernel.Proofs.SlotModelUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Started (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) (ip : Addr) (d : PlatformState) : Prop where
  env : EnvValid c6iMetalLayout e
  covered : CoveredPrefix e sig b (k+1)
  state : traceWith e sig b (k+1) = d
  origin : Origin (traceWith e sig b) k i ip (view d)
  selected : SlotModel.Selected w e i d
  data : DataKept (traceWith e sig b k) d

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {i : Fin 16} {k j n : Nat} {ip : Addr}

structure Arrived (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) (d : PlatformState)
    (cost j : Nat) (c : PlatformState) : Prop where
  covered : CoveredPrefix e sig b j
  state : traceWith e sig b j = c
  length : k+1+cost ≤ j
  path : Span e sig (KernelChecked w e sig) (k+1) d j c
  selected : SlotModel.Selected w e i c
  kept : Kept d c
  data : DataKept (traceWith e sig b k) c

theorem Started.arrive (h : Started w e sig b k i ip d)
    {Q : PlatformState → Prop}
    (plan : Resume.PlanCost e sig (KernelChecked w e sig) n (k+1) d (fun _ a =>
      SlotModel.Selected w e i a ∧ Kept d a ∧ DataKept d a ∧ Q a)) :
    Resume.PlanCost e sig (KernelChecked w e sig) n (k+1) d (fun t a =>
      Arrived w e sig b k i d n t a ∧ Q a) := by
  apply plan.history.weaken
  rintro t a ⟨path,le,sel,keep,data,out⟩
  obtain ⟨cov,eq,_⟩ := path.traced h.state h.covered
  exact ⟨⟨cov,eq,le,path,sel,keep,h.data.trans data⟩,out⟩

theorem Started.fresh (h : Started w e sig b k i ip d) :
    Resume.PlanCost e sig (KernelChecked w e sig) 162 (k+1) d (fun t a =>
      Arrived w e sig b k i d 162 t a ∧ FreshAt (traceWith e sig b) k i (view d) (view a)) :=
  h.arrive (h.origin.freshPlan h.env h.selected (.refl _))

end Kernel.Proofs.Direct.SlotModel.SysTransition
