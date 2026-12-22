import Kernel.Proofs.ProcessOutExecCleanupBefore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.UserMap (cr3Addr)
open SlotModel.FaultDispatch (ExitStack CleanupStep cleanupCost)
open SlotModel.FaultDispatch.PrepCleanup (CleanTick Tick)
open SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent)
open SlotModel.ProcessRun.Family
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {b c : PlatformState} {i : Fin 16} {ad ret : Addr}

theorem cleanupOf (cleanup : CleanupBefore) : Cleanup := by
  intro w e sig k s i a b he sel pc sp ha bx idx paging cur field
  exact (cleanup (k := k) (sig := sig) he sel pc sp ha bx idx paging cur field).map
    fun _ _ _ _ _ step => step.1

theorem loadOf (load : LoadBefore) : Load := by
  intro w e sig b k i j a n l c ip v cut hb
  obtain ⟨cost,path⟩ := load v cut hb
  exact ⟨cost,path.map fun _ _ _ _ _ step => step.1⟩

theorem contextOf (context : ContextBefore) (fresh : Fresh) : Context := by
  intro w e sig b k i j a n t d ip v cut words
  obtain ⟨cost,path⟩ := context v cut
  have start := path.map (Q := WithInodes (ExecBodyStep w e sig b i))
    fun _ _ _ _ _ step => step.1
  refine ⟨cost + 37,start.bind (m := 37) ?_⟩
  rintro l f ⟨⟨u,z,vec,written⟩,fr⟩
  have tail := fresh written vec cut words
  apply (tail.map (Q := WithInodes (ExecBodyStep w e sig b i))
    fun _ _ _ _ _ step => ⟨.inr (.inr (.inl (.inl step.1))),step.2⟩).weaken
  rintro _ _ ⟨out,kept⟩
  exact ⟨out,fr.trans (kept.mono fun _ hp => hp)⟩

end Kernel.Proofs.Direct.ProcessOutside.Exec
