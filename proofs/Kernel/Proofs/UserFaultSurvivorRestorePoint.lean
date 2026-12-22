import Kernel.Proofs.UserFaultSurvivorRoot
import Kernel.Proofs.ScheduleRunRoundChoose
import Kernel.Proofs.SlotModelReturnPlan
import Kernel.Proofs.RegistrySlots
import Kernel.Proofs.UserFaultSurvivorRestore
import Kernel.Proofs.PrepCleanupFollowRichMx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (LoadSite LoadTarget InstallBytes Locals
  RootCall root_call_view owner_root_call_logged carry_prior)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.UserRun (TableFrame UserMemory)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {base b c x : PlatformState} {k j : Nat} {v : Fin 16} {fs ret : Addr}
  {a d : PlatformState} {o : StepObs}

abbrev RestoreTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (v : Fin 16) :
    Check := fun j a c o =>
  InstallTick w e sig j a c o ∨ PrepCleanup.RootRich w e sig (some v) j a c o

theorem RestoreTick.checked (h : RestoreTick w e sig v j a d o) (edge : Edge e sig j a d o) :
    Assembly.Slice.CheckedTick w e sig base j a d o := by
  rcases h with i | r
  · exact i.checked edge
  · exact rootStepChecked r.1.1

theorem RestoreTick.roles (h : RestoreTick w e sig v j a d o) :
    Frame ProcessRun.RoleBytes a.cpu.external d.cpu.external ∧ Registry.PC.skip a := by
  rcases h with i | r
  · exact i.roles
  · exact ⟨r.1.2.1.mono fun _ hp => .inl hp,r.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem descriptors_stable (hw : valid w) {p : Addr} (hp : Descriptors.Area p) :
    Resume.StableByte w p := by
  have prot : UserState.Protected p := .inr hp
  refine ⟨?_,fun hit => prot.off_nic hw
    (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)⟩
  change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1208000 at hp
  rw [InterruptFrame.inside]
  omega

structure RestoreReached (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (k : Nat)
    (x : PlatformState) (v : Fin 16) (fs : Addr) (l : Nat) (f : PlatformState) : Prop where
  history : ∃ n₁ a₁ n₂ a₂ n₃ a₃, k + 2 ≤ n₁ ∧ Span e sig (InstallTick w e sig) k x n₁ a₁ ∧
    n₁ + 5 ≤ n₂ ∧ Span e sig (PrepCleanup.RichStep w e sig) n₁ a₁ n₂ a₂ ∧
    n₂ + 2 ≤ n₃ ∧ Span e sig (PrepCleanup.RootRich w e sig (some v)) n₂ a₂ n₃ a₃ ∧
    n₃ + 18 ≤ l ∧ Span e sig (InstallTick w e sig) n₃ a₃ l f ∧ SurvivorRooted w e v x a₃
  loaded : FaultLoaded w e v fs x f
  memory : UserMemory f.cpu.external
  gdt : WordAt f.cpu.external 0x1200018 0x00cf13000000ffff
  mxcsr : FxState.ValidMXCSR f.cpu.MXCSR

structure RestorePoint (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) (v : Fin 16) (ret : Addr) (l : Nat)
    (f : PlatformState) : Prop where
  checked : Span e sig (Assembly.Slice.CheckedTick w e sig b) k x l f
  typed : Span e sig (RestoreTick w e sig v) k x l f
  bound : k + 27 ≤ l
  reached : RestoreReached w e sig k x v (memLoad x.cpu.external (fieldAddr v 736) 64) l f
  word : memLoad f.cpu.external 0x123ff48 64 = ret
  prior : UserRun.Prior sig l f
  covered : CoveredPrefix e sig b l
  actual : traceWith e sig b l = f

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
