import Kernel.Proofs.FamilyPathsResolveCallerSlot
import Kernel.Proofs.FsRunHandoff

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Transport Kernel.Proofs.KernelObjects.Ramfs
open SlotModel SlotModel.FsRun.Resolve
set_option autoImplicit false
set_option maxRecDepth 8192

def ResolveTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun j a b o => CallTickS w e sig j a b o ∧ Frame Direct.FsRun.Metadata a.cpu.external b.cpu.external

def ResolvePrefix : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
    {k : Nat} {s ret : Addr} {i : Fin 16},
    KernelHandler w e sig → SlotModel.HighCert.Ready w e a → KernelState a →
    restricted w a.cpu.external → (view a).pc = 0x203f10 → (view a).regs[4] = s+184 →
    Stack s → memLoad (view a).ram (s+184) 64 = ret →
    (view a).regs[7] = proc Direct.FsRun.lm i → Buffer (view a).regs[2] →
    Direct.UserMap.LayoutWords (view a).ram → UserState.Tree (view a).ram i →
    UserRun.SlotBacked (view a).ram i → i ≠ 0 → NameBuf (view a).regs[9] →
    Separate (view a).regs[2] 256 (view a).regs[9] 61 → Outputs (view a) s →
    ret.toNat < 2^30 → (SlotModel.FsRun.Resolve.cwd (view a).ram i).toNat < 256 →
    (∀ p, p < 256 → (inoParent (view a).ram p).toNat < 256) →
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ResolveTick w e sig) cost k a
      (Linked.CallResult w e sig k a s ret)

end Kernel.Proofs.Direct.ProcessOutside
