import Kernel.Proofs.ProcessRunActiveExit
import Kernel.Proofs.ProcessRunSurvivors

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (CleanupStep ExitStack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {b c d : PlatformState} {m n : Ram} {i : Fin 16} {a ret : Addr} {code : BitVec 32}

theorem final_roles (mem : Frame Inputs (result m i code) n) :
    Frame RoleBytes (result m i code) n :=
  mem.mono fun _ hp => .inl (role_workspace hp)

theorem final_tables (mem : Frame Inputs (result m i code) n) :
    Frame BootPT.area m n := by
  refine Frame.trans ((result_fixed m i code).mono ?_) (mem.mono fun _ hp => Inputs.tables hp)
  intro p hp
  unfold BootPT.area at hp
  unfold fixed Window
  exact ⟨fun _ => by omega,by omega⟩

theorem final_stack (mem : Frame Inputs (result m i code) n) :
    Frame (Window 0x1220000 0x20000) m n := by
  refine Frame.trans ((result_fixed m i code).mono ?_) (mem.mono ?_)
  · intro p hp
    unfold Window at hp
    unfold fixed Window
    exact ⟨fun _ => by omega,by omega⟩
  · intro p hp
    exact Workspace.input (.inr (.inl hp))

theorem final_saved (ha : ExitStack a) (mem : Frame Inputs (result c.cpu.external i code) n)
    (saved : ExitSaved b.cpu.GPR a ret c.cpu.external) : ExitSaved b.cpu.GPR a ret n := by
  apply saved.frame ha.area
  apply (final_stack mem).mono
  intro p hp
  have := ha.lo
  have := ha.hi
  unfold Window at hp ⊢
  omega

theorem final_outer (ha : ExitStack a) (mem : Frame Inputs (result c.cpu.external i code) n)
    (stack : Frame (Window (a.toNat + 40) (0x1240000 - (a.toNat + 40))) b.cpu.external c.cpu.external) :
    Frame (Window (a.toNat + 40) (0x1240000 - (a.toNat + 40))) b.cpu.external n := by
  apply stack.trans
  apply (final_stack mem).mono
  intro p hp
  have := ha.lo
  have := ha.hi
  unfold Window at hp ⊢
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem final_live (entry : OrphanEntry w e i a ret b c)
    (mem : Frame Inputs (result c.cpu.external i (exitStatus (view b))) d.cpu.external)
    (t : Fin 16) : Transport.live lm d t ↔ t ≠ i ∧ Transport.live lm b t := by
  rw [survivors (b := c) (c := d) (final_roles mem) t]
  have eq : FieldEq b c t lm.procStateOff := role_eq entry.roles t (by decide) (by decide)
  unfold FieldEq field at eq
  unfold Transport.live
  rw [eq]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan
