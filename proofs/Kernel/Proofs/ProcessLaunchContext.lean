import Kernel.Proofs.AssemblySlicePeerBase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (StartupBytes)
open RunGuardCold (adminPath)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat}

theorem InstalledAt.context (src : InstalledAt w e sig b k) (hb : Booted pin w e b)
    (role : RoleLoader.Role) (ne : role.slot.val ≠ 0) :
    RoleLoader.Context (traceWith e sig b k).cpu.external role.slot
      (bump (Elf.elfEntry (role.bytes w))) 0x103feffc0 := by
  obtain ⟨⟨_,_,_,install⟩,_⟩ := src
  obtain ⟨_,_,_,_,_,_,input,_,_,_,_,ret,_,_,_,launch,_⟩ := install
  obtain ⟨_,_,_,_,_,_,first,trace⟩ := launch.via
  have init := input.initial.stable hb.1 ret.frame
  have ctx := (init.context role).frame (first.frame.mono fun _ hp => StartupBytes.context hp)
  apply ctx.frame
  apply trace.frame.mono
  intro p hp
  unfold RoleLoader.ContextRegion RoleLoader.SavedRegion Kernel.Proofs.Direct.Window at hp
  rw [RoleLoader.proc_nat] at hp
  refine ⟨SlotModel.Workspace.input (.inl (by omega)),?_⟩
  change (¬ Kernel.Proofs.Direct.Window 0x123ff50 176 p) ∧ ¬ Kernel.Proofs.Direct.Window 0x20d4dc 4 p
  unfold Kernel.Proofs.Direct.Window
  omega

theorem firstContext (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k)
    (role : RoleLoader.Role) (ne : role.slot.val ≠ 0) :
    RoleLoader.Context (traceWith e sig b k).cpu.external role.slot
      (bump (Elf.elfEntry (role.bytes w))) 0x103feffc0 :=
  (installedAtFirst hb (adminPath hb sig) first).context hb role ne

end Kernel.Proofs.Direct.Assembly.Slice
