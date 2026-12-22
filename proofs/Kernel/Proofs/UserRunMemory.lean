import Kernel.Proofs.UserRunNmi
import Kernel.Proofs.UserAccessHoles
import Kernel.Proofs.UserFaultReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

structure UserMemory (m : Ram) : Prop where
  holes : UserAccess.Holes m
  installed : UserFault.Installed m
  trap : TrapBacked m
  nmi : InterruptFrame.Backed m
  slots : ∀ j, SlotBacked m j

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a b c : PlatformState} {i : Fin 16} {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem UserMemory.raise (h : UserMemory c.cpu.external) (s : Option AsyncSignal) :
    UserMemory (raiseSignal s c).cpu.external :=
  (raised_fields s c).2.2.2.2.1.symm ▸ h

theorem Retired.holes (r : Retired w e sig k c i t) (h : At I w e sig b k c)
    (holes : UserAccess.Holes c.cpu.external) :
    UserAccess.Holes (complete e (raiseSignal (sig k) c) t).1.cpu.external :=
  holes.keep ((r.full_frame h).mono fun _ hp => .inr (.inr (.inl hp)))

theorem Retired.memory (r : Retired w e sig k c i t) (h : At I w e sig b k c)
    (old : UserMemory c.cpu.external)
    (store : ∀ p, (peek (raiseSignal (sig k) c).cpu.external p).isSome →
      (peek t.external.ram p).isSome) :
    UserMemory (complete e (raiseSignal (sig k) c) t).1.cpu.external := by
  have raised := old.raise (sig k)
  have cfg := (congrArg NicState.cfg (raised_fields (sig k) c).1).trans h.cfg
  have dma := congrArg (·.dma) cfg |>.trans (entry h.boot).dma
  have bar := congrArg (·.mmioBase) cfg |>.trans (entry h.boot).bar
  have backing := backing_after h.boot.1 r.step dma bar raised.trap raised.slots store
  refine ⟨r.holes h old.holes,old.installed.frame ?_,backing.1,?_,backing.2⟩
  · exact (protected_frame (r.full_frame h)).mono fun _ hp =>
      UserFault.visible_protected (i := i) (.inr (.inr hp))
  · have nmi : InterruptFrame.Backed t.external.ram := fun p hp => store p (raised.nmi p hp)
    exact nmi.frame (device_frame_on r.step.retire r.step.ram dma bar
      fun _ hp => InterruptFrame.off_nic h.boot.1 hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem nmi_backing (e : PlatformEnv) (a : PlatformState) (p : Addr)
    (h : (peek a.cpu.external p).isSome) :
    (peek (RunNmi.enter (input e a)).external.ram p).isSome := by
  by_cases hit : NmiFrameBytes awsInterruptProfile p
  · rw [RunNmi.enter_bus]
    exact (InterruptFrame.saved a.cpu (input e a).external).backed p hit
  · rw [RunNmi.enter_frame e a p hit]
    exact h

omit [Kernel.Proofs.NetworkConfig] in
theorem Retired.registers (r : Retired w e sig k c i t)
    (ctrl : UserInstr.Controls (input e (raiseSignal (sig k) c)) t)
    (mx : t.FXSAVE_MXCSR_Mask = (raiseSignal (sig k) c).cpu.FXSAVE_MXCSR_Mask) :
    UserState.Preserves c.cpu (complete e (raiseSignal (sig k) c) t).1.cpu := by
  have regs := r.writes.system
  rcases eq : sig k with _ | (_ | _) <;> rw [eq] at ctrl mx <;>
    exact ⟨regs,ctrl.pat,ctrl.deft,ctrl.fixed,ctrl.base,ctrl.mask,mx⟩

end Kernel.Proofs.Direct.UserRun
