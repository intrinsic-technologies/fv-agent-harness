import Kernel.Proofs.RegistryPCFirstCut
import Kernel.Proofs.FsRunReply
import Kernel.Proofs.FsRecoverySlice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 230000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {model a c : PlatformState} {i j : Nat}

theorem FirstLaunch.tableFrame (h : FirstLaunch w e sig model up i a j c) :
    Frame FsRun.TableBytes a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,_,_,start,entry⟩ := h.via
  exact (SlotModel.FsRecovery.Slice.startup_fields start.frame).trans
    (entry.frame.mono fun _ hp => ⟨hp.records.input,hp.restore 0⟩)

theorem FirstLaunch.files (h : FirstLaunch w e sig model up i a j c)
    (inv : FsRun.RuntimeTables w a.cpu.external) : FsRun.RuntimeTables w c.cpu.external := by
  have metadata : Frame FsRun.Metadata a.cpu.external c.cpu.external :=
    h.tableFrame.mono fun _ hp => .inl hp
  have post := h.user.system
  exact ⟨inv.boot.tables metadata post.files,inv.dir.metadata metadata,
    post.files,post.balanced,post.ends⟩

end Kernel.Proofs.Registry
