import Kernel.Proofs.PrepCopyPipePlan
import Kernel.Proofs.FsRunHandoff
import Kernel.Proofs.PrepCopyPipe

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (BootState Metadata)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
  {p : Fin 16} {n : Nat} {x y : View}

theorem metaInput {q : Addr} (h : Metadata q) : Inputs q := by
  rcases h with h|h
  · unfold Window at h
    exact .inr (.inr (.inl (by unfold inData; omega)))
  · exact SlotModel.Workspace.input (.inl (by omega))

theorem WritePost.metadata (h : WritePost p n x y) : Frame Metadata x.ram y.ram := by
  refine h.frame.mono ?_
  intro q hq
  unfold outsideWrite
  unfold Metadata Window at *
  rw [data_nat,count_nat]
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem Arrived.filesystem {Q : View → Prop} (h : Arrived w e b p Q c)
    (fr : ∀ y, Q y → Frame Metadata b.cpu.external y.ram)
    (fs : BootState w b.cpu.external) (t : FdTables b.cpu.external) :
    BootState w c.cpu.external := by
  obtain ⟨y,post,mt⟩ := h.result
  exact fs.tables ((fr _ post).trans (mt.mem.mono fun _ => metaInput)) (h.tables t)

theorem Arrived.afterWrite (h : Arrived w e b p (WritePost p n (view b)) c)
    (fs : BootState w b.cpu.external) (t : FdTables b.cpu.external) :
    BootState w c.cpu.external :=
  h.filesystem (fun _ post => post.metadata) fs t

end Kernel.Proofs.Direct.PrepCopy.Pipe
