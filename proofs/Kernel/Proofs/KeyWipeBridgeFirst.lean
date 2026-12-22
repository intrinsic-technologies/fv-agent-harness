import Kernel.Proofs.KeyWipeBridgeSource
import Kernel.Proofs.KeyHandoffInteriorStartup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {up : Bool} {i n : Nat}

theorem WipeSource.toFirst (h : WipeSource w e sig b up i a) :
    Resume.PlanCost e sig (WipeKernel e sig) 2867 i a (AtFirst w e sig b) :=
  wipe_to_first h.restore h.call.boot.2.1

theorem WipeSource.entry (h : WipeSource w e sig b up i a)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : i + 2867 ≤ n ∧ Entry w e sig b n := by
  obtain ⟨atI,cov,pre,_⟩ := h.atCall
  have lo := Nat.le_of_not_lt fun lt => pre n lt first.1
  obtain ⟨l,_,_,_,_,length,_,entry⟩ := before_user h.toFirst.history.toPrefix
    atI cov (fun check => check.2) lo first.1
  have same := entry.first.unique first
  subst l
  exact ⟨length,entry⟩

def AtSource (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Resume.Post := fun i a => ∃ up, WipeSource w e sig b up i a

theorem Startup.ofSource
    (plan : ∀ {w e b}, Booted pin w e b → ∀ sig,
      Resume.PrefixPlan e sig (Assembly.Tick w e sig b) 0 b (AtSource w e sig b)) :
    Startup := by
  intro w e b hb sig
  apply ((plan hb sig).map (Q := fun _ x _ _ => x.cpu.CPL = 0)
    (fun _ _ _ _ _ step => step.kernel)).bind
  rintro i a ⟨up,source⟩
  exact restore_prefix source.restore

end Kernel.Proofs.Direct.KeyHandoff
