import Kernel.Proofs.AssemblyStrongKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (ParkKeep costCarry reads_service)
open SlotModel.NanoTime.Sys (WithControl)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {a c : PlatformState} {o : StepObs} {K : Addr → Prop}
  {J : Addr → UInt8 → Prop} {R : Resume.Post} {C : Prop}

def TameKernel.Service (C : Prop) (K : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  WithControl (SlotModel.HighCert.KernelCode.Checked (fun _ => False) J w e sig
    (SlotModel.HighCert.TameCheck C K w e sig))

theorem TameKernel.Service.promote (hit : TameKernel.Service C K J w e sig k a c o)
    (root : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some v → v = 0) :
    TameKernel K J w e sig k a c o := by
  obtain ⟨⟨trace,⟨⟨live,_⟩,avoid⟩,skip,mx⟩,ctrl⟩ := hit
  refine ⟨⟨trace,⟨⟨live,fun _ => reads_service ?_⟩,avoid⟩,skip,mx⟩,ctrl⟩
  intro v active
  rw [(SlotModel.Kept.raise a (sig k)).root] at active
  exact root v active

end Kernel.Proofs.Direct.Assembly.Slice
