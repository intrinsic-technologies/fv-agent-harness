import Kernel.Proofs.FamilyFilesDentsNames
import Kernel.Proofs.FamilyFilesFstatPrepare

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h a c : PlatformState} {slot : Fin 16} {j i l k : Nat} {n : BitVec 16}

theorem CopyContext.afterDents (ctx : CopyContext w e slot h) (s : SegEnd w e sig b l h k c)
    (fr : Frame dentsKeep (view h).ram (view c).ram) : CopyContext w e slot c := by
  have tables : Frame BootPT.area h.cpu.external c.cpu.external := by
    apply fr.mono
    intro p hp
    refine ⟨Direct.Inputs.tables hp,?_⟩
    unfold BootPT.area at hp
    unfold Scratch Window
    omega
  have layout : Frame Direct.UserMap.layoutArea h.cpu.external c.cpu.external := by
    apply fr.mono
    intro p hp
    unfold Direct.UserMap.layoutArea Window at hp
    refine ⟨.inr (.inr (.inl ?_)),?_⟩
    · unfold inData
      omega
    · unfold Scratch Window
      omega
  refine ⟨⟨s.ready,?_,fun p hp => s.backing p (ctx.ready.aperture p hp)⟩,
    ctx.resident.layout.frame layout,
    ctx.resident.tree.frame (tables.mono (UserState.pages_area slot)),
    fun p hp => s.backing p (ctx.resident.backed p hp),s.ready.present⟩
  rw [s.kept.root]
  exact ctx.ready.root.frame s.kept.tables

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
