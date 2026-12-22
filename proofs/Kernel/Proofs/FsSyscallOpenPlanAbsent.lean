import Kernel.Proofs.FsSyscallOpenPlanExists

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoId inodeAddr_bounds)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

variable {K : Addr → Prop} {m : Ram} {x : View} {i : Nat}

theorem clearCallA (hK : ∀ q, K q → ¬ Area q) (h : InodeScan m i x) (pc : x.pc = 0x203bb7)
    (bx : x.regs[3] = BitVec.ofNat 64 (8296*i)) (zr : x.regs[13] = 0) (hi : i < 256) :
    OtherCert K 5 x (OpenFill m i) := by
  have bounds := inodeAddr_bounds hi
  apply AvoidCert.atPc pc
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bb7 rfl unchanged rfl) with [bx,Paths.scanBase]
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bbe rfl unchanged rfl) with [h.bp]
  · slot_guard []
  · exact avoidStack hK _ (by decide) (by decide) _
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bc2 rfl unchanged rfl) with []
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bc7 rfl unchanged rfl) with []
  refine AvoidCert.call (markOther _ _ FsRun.OpenAlloc.ip203bc9 rfl unchanged rfl) 0x206ef0 0x203bce
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals direct_regs [h.sp]
  · slot_guard []
  · exact avoidStack hK _ (by decide) (by decide) _
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,by decide,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp [bump]
  · intro _
    exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩
  · slot_guard []
  · intro _
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · exact word64_at _ _ _
  · simp [Direct.Fill.value] <;> rfl
  all_goals simp [h.bp,h.name,h.idx,h.field,h.ram,bx,zr]

section
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}

def ScanOut (m : Ram) (u : View) : Prop :=
  (u.pc = 0x203bb7 ∧ ∃ i, 1 ≤ i ∧ i < 256 ∧ InodeScan m i u ∧
    u.regs[3] = BitVec.ofNat 64 (8296*i) ∧ u.regs[13] = 0 ∧ inoId m i = 0) ∨
  (u.pc = 0x203c54 ∧ InodeScan m 256 u)

end

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
