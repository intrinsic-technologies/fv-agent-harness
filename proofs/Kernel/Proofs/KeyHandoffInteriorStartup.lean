import Kernel.Proofs.KeyHandoffInteriorPlan
import Kernel.Proofs.KeyWipeBridgeXor
import Kernel.Proofs.KeyWipeBridgeCopy

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {i : Fin 16} {j k n : Nat} {o : StepObs} {ip : Addr}
  {P : Check} {R Z : Resume.Post}

variable {online : Bool}

def AtFirst (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Resume.Post :=
  fun k x => traceWith e sig b k = x ∧ Entry w e sig b k

theorem RestoreCut.toFirst (h : RestoreCut w e sig b j a) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (WipeKernel e sig) 157 j a (AtFirst w e sig b) := by
  obtain ⟨online,ip,sp,⟨start,pc,r12,tf,rsp,rd,ctx,root,cur⟩,ipLow,spLow,prior,logs⟩ := h
  have plan := launch_plan start he pc r12 tf rsp rd ctx ipLow spLow root cur
  apply (plan.history.map (Q := WipeKernel e sig) (fun _ _ _ _ _ step =>
    ⟨Clean.protectedLaunch step.original,step.priv⟩)).weaken
  rintro k y ⟨path,_,done⟩
  have atY := done.state
  subst y
  have original := path.map (Q := Registry.PC.protect (Registry.LaunchStep w e sig))
    fun _ _ _ _ _ step => step.original
  exact ⟨rfl,⟨online,ip,sp,done⟩,done.history (prior.through start.state start.covered original),
    logs.launch start.state original⟩

theorem wipe_to_first (plan : Resume.PlanCost e sig (WipeKernel e sig) n j a
    (WipeRestore w e sig b)) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (WipeKernel e sig) (n+157) j a (AtFirst w e sig b) :=
  plan.bind fun out => RestoreCut.toFirst out he

theorem XorGate.restore (h : XorGate w e sig b online 0x208c33 j a)
    (he : EnvValid c6iMetalLayout e) :
    Resume.PrefixPlan e sig (fun _ x _ _ => x.cpu.CPL = 0) j a (RestoreCut w e sig b) :=
  restore_prefix (h.toRestoreChecked he)

end Kernel.Proofs.Direct.KeyHandoff
