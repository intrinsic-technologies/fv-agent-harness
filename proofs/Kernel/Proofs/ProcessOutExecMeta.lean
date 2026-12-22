import Kernel.Proofs.ProcessOutExecCleanupBefore
import Kernel.Proofs.PrepCopyPipeFs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (entryAddr)
open Direct.UserMap (cr3Addr)
open SlotModel.FaultDispatch (ExitStack Cleaned cleanupCost)
open SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent)
set_option autoImplicit false
set_option maxRecDepth 8192

open SlotModel.ProcessRun.Family
set_option maxHeartbeats 400000

def BeforeMeta (P : Check) : Check :=
  fun k a c o => (P k a c o ∧ Frame FsRun.Metadata a.cpu.external c.cpu.external) ∧
    a.cpu.RIP ≠ 0x200cae

def LoadMeta : Prop :=
  ∀ {w e sig b k i j a n l c ip}, ExecImageVisit w e sig b k i j a n l c →
    CommitInput w e sig b k i ip j a → Booted pin w e b →
    ∃ cost, Resume.PlanCost e sig (BeforeMeta (ExecBodyStep w e sig b i)) cost l c
      (fun q y => ExecLoadOutcome w e sig b i j a n q y ∧
        Frame ExecLoadQueueBytes c.cpu.external y.cpu.external)

def ContextMeta : Prop :=
  ∀ {w e sig b k i j a n t d ip}, ExecMapped w e sig b i j a n t d →
    CommitInput w e sig b k i ip j a →
    ∃ cost, Resume.PlanCost e sig (BeforeMeta (ExecBodyStep w e sig b i)) cost t d
      (fun l f => (∃ u z, ExecVectors w e sig b i j a n u z ∧
        ExecCommitted w e sig b i j a z.cpu.external l f) ∧
        Frame ExecLoadQueueBytes d.cpu.external f.cpu.external)

def CleanupMeta : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
    {s i : Fin 16} {a : Addr} {b : PlatformState},
    EnvValid c6iMetalLayout e → SlotModel.Trap.Selected w e s b →
    b.cpu.RIP = 0x200fbd → b.cpu.GPR[4] = a → ExitStack a →
    b.cpu.GPR[3] = entryAddr i → b.cpu.GPR[15] = bump i.val →
    Paging.LayoutWords b.cpu.external →
    ramReadU32 b.cpu.external KernelLinkMap.pinned.currentSlotAddr = s.val.toUInt32 →
    (s = i → memLoad b.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) →
    Resume.PlanCost e sig (BeforeMeta (CleanupEvent w e sig)) (cleanupCost b.cpu.external s i) k b
      (fun _ c => Cleaned w e s i a b c)

omit [Kernel.Proofs.NetworkConfig] in
theorem toInodes {P : Check} {k a c o} (step : BeforeMeta P k a c o) : Before P k a c o := by
  refine ⟨⟨step.1.1,step.1.2.mono ?_⟩,step.2⟩
  intro p hp
  right
  unfold Window at hp
  omega

theorem loadBeforeOf (load : LoadMeta) : LoadBefore := by
  intro w e sig b k i j a n l c ip v cut hb
  obtain ⟨cost,path⟩ := load v cut hb
  exact ⟨cost,path.map fun _ _ _ _ _ step => toInodes step⟩

theorem contextBeforeOf (context : ContextMeta) : ContextBefore := by
  intro w e sig b k i j a n t d ip v cut
  obtain ⟨cost,path⟩ := context v cut
  exact ⟨cost,path.map fun _ _ _ _ _ step => toInodes step⟩

theorem cleanupBeforeOf (cleanup : CleanupMeta) : CleanupBefore := by
  intro w e sig k s i a b he sel pc sp ha bx idx paging cur field
  exact (cleanup (k := k) (sig := sig) he sel pc sp ha bx idx paging cur field).map
    fun _ _ _ _ _ step => toInodes step

end Kernel.Proofs.Direct.ProcessOutside.Exec
