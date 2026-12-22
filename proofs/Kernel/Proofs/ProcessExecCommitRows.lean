import Kernel.Proofs.ProcessExecCommitStages
import Kernel.Proofs.FileExecRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
open Direct.ProcessRun (entryAddr)
open Direct.UserMap (cr3Addr)
open SlotModel.FaultDispatch (ExitStack Cleaned cleanupCost)
open SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent)
set_option autoImplicit false
set_option maxRecDepth 8192

def WithBytes (K : Addr → Prop) (C : Check) : Check :=
  fun k a c o => C k a c o ∧ Frame K a.cpu.external c.cpu.external

def LoadWith (K : Addr → Prop) : Prop :=
  ∀ {w e sig b k i j a n l c ip}, ExecImageVisit w e sig b k i j a n l c →
    CommitInput w e sig b k i ip j a → Booted pin w e b →
    ∃ cost, Ordinary.Cost e sig (WithBytes K (ExecBodyStep w e sig b i)) cost l c
      (fun q y => ExecLoadOutcome w e sig b i j a n q y ∧
        Frame ExecLoadQueueBytes c.cpu.external y.cpu.external)

def ContextWith (K : Addr → Prop) : Prop :=
  ∀ {w e sig b k i j a n t d ip}, ExecMapped w e sig b i j a n t d →
    CommitInput w e sig b k i ip j a →
    ∃ cost, Ordinary.Cost e sig (WithBytes K (ExecBodyStep w e sig b i)) cost t d
      (fun l f => (∃ u z, ExecVectors w e sig b i j a n u z ∧
        ExecCommitted w e sig b i j a z.cpu.external l f) ∧
        Frame ExecLoadQueueBytes d.cpu.external f.cpu.external)

def CleanupWith (K : Addr → Prop) : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
    {s i : Fin 16} {a : Addr} {b : PlatformState},
    EnvValid c6iMetalLayout e → SlotModel.Trap.Selected w e s b →
    b.cpu.RIP = 0x200fbd → b.cpu.GPR[4] = a → ExitStack a →
    b.cpu.GPR[3] = entryAddr i → b.cpu.GPR[15] = bump i.val →
    Paging.LayoutWords b.cpu.external →
    ramReadU32 b.cpu.external KernelLinkMap.pinned.currentSlotAddr = s.val.toUInt32 →
    (s = i → memLoad b.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) →
    Ordinary.Cost e sig (WithBytes K (CleanupEvent w e sig)) (cleanupCost b.cpu.external s i) k b
      (fun _ c => Cleaned w e s i a b c)

structure Transfer (P : Ram → Prop) : Prop where
  frame : ∀ {m n}, Frame SlotModel.SysSeek.ReadByte m n →
    Frame c6iMetalLayout.ramfsPool.contains m n → P m → P n
  sweep : ∀ {w e sig b k i j a n l c}, valid w →
    AtImageCall w e sig b i a l c → ExecImageVisit w e sig b k i j a n l c →
    P a.cpu.external → P c.cpu.external
  release : ∀ {w e sig j a l c i}, valid w →
    SlotModel.ReleaseVisit w e sig i i 0x123fe70 0x201c48 j a l c →
    P a.cpu.external → P c.cpu.external

def ScheduleStages : Prop :=
  LoadWith FsRun.Metadata → ContextWith FsRun.Metadata → CleanupWith FsRun.Metadata →
    ∀ {P}, Transfer P → ToSchedule P

end Kernel.Proofs.Direct.ProcessFiles.Exec
