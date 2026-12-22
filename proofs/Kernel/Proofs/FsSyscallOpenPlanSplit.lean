import Kernel.Proofs.FsSyscallOpenPlanMid

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (Scratch)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.Direct.NetRun.DenialVisit (LeafCert Widen)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {k : Nat} {rs : Direct.ProcessRun.Regs} {m : Ram} {z y u : View} {p : Fin 16}

theorem splitExit (res : OpenResolved rs m z) (h : AtSplit rs p z y) (pc : u.pc = 0x203efe)
    (sp : u.regs[4] = 0x123fed0) (nb : u.regs[0] ≠ 0x4000000000000000)
    (fr : Frame (fun q : Addr => ¬ Window 0x123fe00 0xe8 q) y.ram u.ram) :
    LeafCert ReleaseAll 8 u (HeadExit rs z) := by
  have st := allocStores z.ram (0x123ff10 : Addr)
  rw [← h.ram] at st
  refine exitA pc sp (res.saved.frame ((st.mono ?_).trans (fr.mono ?_))) nb
    ((st.mono ?_).trans (fr.mono ?_))
  · intro q hq hit
    unfold Window at hq hit
    omega
  · intro q hq hit
    unfold Window at hq hit
    omega
  · intro q hq hit
    exact hq (.inl (by unfold Window at hit ⊢; omega))
  · intro q hq hit
    exact hq (.inl (by unfold Window at hit ⊢; omega))

theorem word_ofNat (v : BitVec 32) : v = BitVec.ofNat 32 v.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt v.isLt).symm)

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
