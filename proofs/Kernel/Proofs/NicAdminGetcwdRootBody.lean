import Kernel.Proofs.NicAdminGetcwdRoute
import Kernel.Proofs.NicAdminGetcwdEndAt
import Kernel.Proofs.NicAdminGetcwdRootAt
import Kernel.Proofs.NicAdminGetcwdCopied

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (LaterUser)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

def KeepRec (q : Addr) : Prop := (Inputs q ∧ BodyKeep q) ∨ FsRun.Records q

theorem KeepRec.inputs {q : Addr} (h : KeepRec q) : Inputs q := by
  rcases h with h | h
  · exact h.1
  · exact FsRun.Records.input h

theorem KeepRec.bounds {q : Addr} (h : KeepRec q) :
    q.toNat < 0x629300 ∨ (0x62a9d8 ≤ q.toNat ∧ q.toNat < 0x62a9ec) ∨
      (0x123ff48 ≤ q.toNat ∧ q.toNat < 0x123ff50) ∨ (0x1a00000 ≤ q.toNat ∧ q.toNat < 0x21a00000) := by
  rcases h with ⟨_,h | h | h | h⟩ | h
  · omega
  · omega
  · unfold BootPT.area at h
    omega
  · omega
  · unfold FsRun.Records at h
    omega

theorem rootRamKeep (rs : Direct.ProcessRun.Regs) (m : Ram) :
    Frame KeepRec m (SlotModel.ProcessRun.getcwdRootRam rs m) := by
  unfold SlotModel.ProcessRun.getcwdRootRam SlotModel.ProcessRun.getcwdFrameRam
  repeat' first
    | exact Frame.refl _
    | refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
  all_goals
    intro p hp lo hi
    have := KeepRec.bounds hp
    simp only [BitVec.reduceToNat] at lo hi
    omega

theorem copyKeep {i : Fin 16} {q : Addr} {n : Nat} {p : Addr} (hp : KeepRec p) :
    ¬ Direct.UserCopy.Bulk.scratch 0x123fe60 p ∧ ¬ Direct.UserCopy.Bulk.dest true i q n p := by
  have b := KeepRec.bounds hp
  refine ⟨?_,fun d => ?_⟩
  · unfold Direct.UserCopy.Bulk.scratch Window
    rw [show ((0x123fe60 : Addr) - 16).toNat = 0x123fe50 from rfl]
    omega
  · have c : (c6iMetalLayout.slotRange i).contains p := by
      simpa [Direct.UserCopy.Bulk.dest] using d
    have := Direct.UserCopy.Bulk.slot_high c
    omega

def GetcwdRax (v : Addr) : Prop :=
  v = 0xfffffffffffffffe ∨ v = 0xffffffffffffffea ∨ v = 0xfffffffffffffff2 ∨ v.toNat ≤ 0x100

theorem GetcwdRax.notBlock {v : Addr} (h : GetcwdRax v) : v ≠ KernelObjects.Dispatch.kBlock := by
  rcases h with h | h | h | h
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide
  · intro hv
    rw [hv] at h
    exact absurd h (by decide)

theorem copyAnswerRax (L v : Addr) (hL : L.toNat ≤ 0x100) :
    GetcwdRax (SlotModel.ProcessRun.copyAnswer L v) := by
  unfold SlotModel.ProcessRun.copyAnswer
  split
  · exact .inr (.inr (.inr hL))
  · exact .inr (.inr (.inl rfl))

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h : PlatformState} {j n k l : Nat} {i : Fin 16} {ip : Addr} {x y : View}

end Kernel.Proofs.Direct.RunGuardCold.Fresh
