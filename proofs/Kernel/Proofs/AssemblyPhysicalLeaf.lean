import Kernel.Proofs.ProcessRingsLogged
import Kernel.Proofs.AssemblyPhysicalPassive
import Kernel.Proofs.AssemblyStrongDispatch
import Kernel.Proofs.SysTransitionPidGuard
import Kernel.Proofs.AssemblyDriverCheckedAvoid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.SysTransition (GuardBytes)
open SlotModel.NanoTime.Sys (clockBytes)
open Kernel.Proofs.Registry.PC.Avoid (OtherStep OtherCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {o : StepObs}
  {P : Addr → Prop} {p : Addr}

def PassiveBytes (p : Addr) : Prop :=
  GuardBytes p ∨ Window 0x20d1f4 4 p ∨ clockBytes p ∨ BudgetBytes p ∨ Window 0x62a9e0 2 p

omit [Kernel.Proofs.NetworkConfig] in
theorem PassiveBytes.bounds (h : PassiveBytes p) :
    (0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x210b10) ∨
    (0x629968 ≤ p.toNat ∧ p.toNat < 0x62a9e2) := by
  rcases h with (u|⟨i,r⟩)|pid|(c|d)|budget|admin
  · left; unfold Window at u; omega
  · left; have := i.isLt; unfold Window at r; omega
  · left; unfold Window at pid; omega
  · left; unfold Window at c; omega
  · right; unfold Window at d; omega
  · right; unfold BudgetBytes Window at budget; omega
  · right; unfold Window at admin; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem PassiveBytes.input (h : PassiveBytes p) : Inputs p := by
  have := h.bounds
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

def Widen (P : Addr → Prop) (p : Addr) : Prop := P p ∨ PassiveBytes p

omit [Kernel.Proofs.NetworkConfig] in
theorem Widen.input (base : ∀ q, P q → Inputs q) (q : Addr) (h : Widen P q) : Inputs q :=
  h.elim (base q) PassiveBytes.input

omit [Kernel.Proofs.NetworkConfig] in
theorem Widen.roles (q : Addr) (h : ProcessRun.RoleBytes q) : Widen P q :=
  .inr (.inl (.inr h))

abbrev LeafCert (P : Addr → Prop) := OtherCert (Widen P)
abbrev Leaf (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  OtherStep (Widen P) w e sig

theorem Leaf.checked (hw : valid w) (s : Leaf P w e sig k a c o) :
    StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o :=
  ⟨StrongTick.avoid s.1 Widen.roles b,
    (RunGuardCold.Altered.Step.ofAvoid s.1 Widen.roles).guarded hw⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
