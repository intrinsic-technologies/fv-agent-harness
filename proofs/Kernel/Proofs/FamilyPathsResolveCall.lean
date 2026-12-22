import Kernel.Proofs.FamilyPathsResolvePlan
import Kernel.Proofs.FamilyPathsResolveJournal
import Kernel.Proofs.AssemblyStrongDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Assembly.Slice (StrongTick StrongCosted)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {k j l : Nat} {s ret : Addr} {i : Fin 16}

abbrev WalkTick := Registry.PC.Avoid.Step Registry.PC.Journal.kept

structure CallResult (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a : PlatformState) (s ret : Addr) (l : Nat) (c : PlatformState) : Prop where
  ready : SlotModel.Ready w e c
  kernel : KernelState c
  kept : SlotModel.Kept a c
  data : SlotModel.DataKept a c
  memory : restricted w c.cpu.external
  result : ∃ y, Post (view a) s ret y ∧ Matches y (view c)
  route : ∃ j b, Span e sig (CopyTick w e sig) k a j b ∧ Span e sig (WalkTick w e sig) j b l c

theorem walkRestricted (path : Span e sig (WalkTick w e sig) j b l c)
    (hm : restricted w b.cpu.external) : restricted w c.cpu.external :=
  path.fold (fun _ d => restricted w d.cpu.external) hm fun _ _ _ _ old _ step =>
    old.frame (step.1.kernel.run.frame.mono fun _ hp => .inr (.inr hp))

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
