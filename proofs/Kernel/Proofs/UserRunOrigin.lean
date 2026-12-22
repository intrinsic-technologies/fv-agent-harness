import Kernel.Proofs.UserRunIssued
import Kernel.Proofs.SysTransitionTrace
import Kernel.Proofs.SlotModelUser
import Kernel.Proofs.TrapLandingSyscall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
open ProcessRun SlotModel.SysTransition
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {b c d f z : PlatformState} {i : Fin 16} {ip : Addr} {o : StepObs}

theorem Issued.origin (h : Issued w e sig b k c i n ip d)
    (atK : RunSecurity.At I w e sig b k c) (roles : Roles (traceWith e sig b) k)
    (runnable : field c i lm.procStateOff = 1)
    (cur : ramReadU32 c.cpu.external lm.currentSlotAddr = i.val.toUInt32) :
    Origin (traceWith e sig b) k i ip (view d) := by
  have state := atK.state
  subst c
  exact ⟨h.entered,roles,runnable,cur,h.frame.mono fun _ hp => hp.input,h.regs,h.landed.pc⟩

theorem Issued.observed (h : Issued w e sig b k c i n ip d)
    (atK : RunSecurity.At I w e sig b k c) (edge : Edge e sig k c d o)
    (roles : Roles (traceWith e sig b) k) (runnable : field c i lm.procStateOff = 1)
    (cur : ramReadU32 c.cpu.external lm.currentSlotAddr = i.val.toUInt32) :
    IssuedAt w e (traceWith e sig b) k i ip := by
  have next := (edge.actual atK.state atK.covered).2.1
  have source := h.origin atK roles runnable cur
  have trace : Origin (traceWith e sig b) k i ip (view (traceWith e sig b (k+1))) :=
    next.symm ▸ source
  refine ⟨trace,next.symm ▸ h.landed,?_,?_,?_⟩
  · rw [next]
    exact h.fields.off
  · rw [next]
    exact h.dispatch.imp (fun p => p.2) (fun p => p.2.1)
  · intro svc
    have eq : i = 0 := Option.some.inj (h.entered.2.1.symm.trans svc.2.1)
    subst i
    refine ⟨Nat.lt_succ_self _,h.entered,svc,rfl,?_⟩
    intro j lo hi
    have idx : j = k+1 := by omega
    subst j
    exact ⟨h.entered.2.2.1,service_next svc trace.guards h.entered.2.2.2.2⟩

end Kernel.Proofs.Direct.UserRun
