import Kernel.Proofs.SysTransitionPhysKeepServiceFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c x y : PlatformState} {k j t first n : Nat} {o : StepObs}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem trapSavedFrame (h : HighCert.TrapSecure D J w e sig k a c o) (hw : valid w)
    (avoid : StoresAvoid PhysKeep0 e sig k a) : Frame (SavedFrame 0) a.cpu.external c.cpu.external := by
  obtain ⟨_,ret',fr⟩ := RunService.cpu_frame h.replays (fun q v mem hq => avoid q v mem (SavedFrame.phys0 hq))
  refine fr.trans (device_frame_on h.edge ret' h.dma (trap_bar h) ?_)
  intro p hp
  have e0 : (Schedule.procTF 0).toNat = 0x20d410 := by simpa using Schedule.procTF_nat 0
  unfold SavedFrame Window at hp
  rw [e0] at hp
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

end Kernel.Proofs.Direct.SlotModel.SysTransition
