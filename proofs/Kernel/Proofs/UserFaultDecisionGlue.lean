import Kernel.Proofs.UserFaultDecisionRich
import Kernel.Proofs.UserFaultFilePlan
import Kernel.Proofs.RunGuardRecurringTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Device)
open Assembly.Slice (LaterUser CheckedTick Costed)
open SlotModel
open SlotModel.TrapLanding (ControlledUser)
open SlotModel.FaultDispatch (AtProc Resources CleanupStep cleanupCost IdleControl ProtectedFiles
  ProtectedControl)
open SlotModel.FaultDispatch.RolesCut (TrapScanStep RoleTick framed_cut through ticks_append)
open SlotModel.ProcessRun (releaseCost releasedRam)
open SlotModel.FsRecovery.Close (UsedAt Retains)
open UserFault (Hardware index)
open RunService (Registration GuardedCpu)
open Kernel.Proofs.Direct.ProcessRun (Roles RoleBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {i : Fin 16} {o : StepObs}

abbrev LandFiles (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Registry.PC.protect (ControlledUser w e sig) k a c o ∧
    SlotModel.TrapLanding.Protection.Files k a c o

abbrev DispatchFiles (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun l a c o => ProtectedControl w e sig l a c o ∧ SlotModel.FaultDispatch.Files l a c o

theorem LandFiles.roles {q : Nat} {a c : PlatformState} {o : StepObs}
    (h : LandFiles w e sig q a c o) :
    Frame RoleBytes a.cpu.external c.cpu.external ∧ Registry.PC.skip a :=
  ⟨h.1.1.1.2.1.mono fun _ hp => .inl (.inr hp),h.1.2⟩

theorem DispatchFiles.roles {q : Nat} {a c : PlatformState} {o : StepObs}
    (h : DispatchFiles w e sig q a c o) :
    Frame RoleBytes a.cpu.external c.cpu.external ∧ Registry.PC.skip a :=
  ⟨h.1.1.1.2.2.mono fun _ hp => .inl (.inr hp),h.1.2⟩

def FaultHistory (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (y : PlatformState) (i : Fin 16) (t : Nat) (f : PlatformState) : Prop :=
  ∃ (j₁ : Nat) (c₁ : PlatformState) (l : Nat) (d : PlatformState) (j : Nat) (c : PlatformState)
    (r : Nat) (a : PlatformState) (n : Nat) (u : PlatformState) (t' : Nat) (z : PlatformState)
    (l₅ : Nat) (a₅ : PlatformState),
    Span e sig (LandFiles w e sig) (k+1) y j₁ c₁ ∧
    Span e sig (DispatchFiles w e sig) j₁ c₁ l d ∧
    Retains d.cpu.external c.cpu.external ∧
    Span e sig (ReleaseTick w e sig d i) l d j c ∧
    (∀ q, UsedAt c.cpu.external q → UsedAt (releasedRam (view d) i 0x123ff00) q) ∧
    Span e sig (SlotModel.FaultDispatch.PrepCleanup.Tick w e sig) j c r a ∧
    Span e sig (TrapScanStep w e sig) r a n u ∧
    Span e sig (ProtectedFiles w e sig) n u t' z ∧
    Span e sig (IdleControl w e sig) t' z l₅ a₅ ∧
    Span e sig (IdleControl w e sig) l₅ a₅ t f ∧
    (Roles (traceWith e sig b) (k+1) → Roles (traceWith e sig b) t) ∧
    (∀ q : Fin 16, q ≠ i → ∀ f : Fin 32,
      ramReadU32 c.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f) =
        ramReadU32 d.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f))

def PickHistory (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (y : PlatformState) (i : Fin 16) (t' : Nat) (z : PlatformState) : Prop :=
  ∃ (j₁ : Nat) (c₁ : PlatformState) (l : Nat) (d : PlatformState) (j : Nat) (c : PlatformState)
    (r : Nat) (a : PlatformState) (n : Nat) (u : PlatformState),
    traceWith e sig b l = d ∧ CoveredPrefix e sig b l ∧
    Span e sig (LandFiles w e sig) (k+1) y j₁ c₁ ∧
    Span e sig (DispatchFiles w e sig) j₁ c₁ l d ∧
    Retains d.cpu.external c.cpu.external ∧
    Span e sig (ReleaseTick w e sig d i) l d j c ∧
    (∀ q, UsedAt c.cpu.external q → UsedAt (releasedRam (view d) i 0x123ff00) q) ∧
    Span e sig (SlotModel.FaultDispatch.PrepCleanup.Tick w e sig) j c r a ∧
    Span e sig (TrapScanStep w e sig) r a n u ∧
    Span e sig (ProtectedFiles w e sig) n u t' z ∧
    (∀ q : Fin 16, q ≠ i → ∀ f : Fin 32,
      ramReadU32 c.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f) =
        ramReadU32 d.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f))

end Kernel.Proofs.Direct.RunGuardCold
