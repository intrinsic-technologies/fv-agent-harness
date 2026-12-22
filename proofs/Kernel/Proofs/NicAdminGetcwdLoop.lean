import Kernel.Proofs.NicAdminGetcwdStep

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

theorem nameLen_exists (m : Ram) (p : Addr) : ∃ L, NameLen m p L := by
  have key : ∀ d n, n + d = 60 → (∀ t, t < n → memLoad m (p + bump t) 8 ≠ 0) →
      ∃ L, NameLen m p L := by
    intro d
    induction d with
    | zero =>
      intro n hn hz
      exact ⟨n,by omega,hz,fun lt => absurd lt (by omega)⟩
    | succ d ih =>
      intro n hn hz
      by_cases z : memLoad m (p + bump n) 8 = 0
      · exact ⟨n,by omega,hz,fun _ => z⟩
      · refine ih (n+1) (by omega) fun t ht => ?_
        by_cases e : t = n
        · subst e
          exact z
        · exact hz t (by omega)
  exact key 60 0 (by omega) fun t ht => absurd ht (by omega)

theorem newposBound (pos : Addr) (L : Nat) (fit : L + 1 ≤ pos.toNat) (lpos : pos.toNat ≤ 0xff)
    (ls : L ≤ 60) : (pos - bump L - 1).toNat ≤ 0xff := by
  have bl : (bump L).toNat = L := by rw [bump,addr_nat (by omega)]
  have s1 : (pos - bump L).toNat = pos.toNat - L := by
    rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; omega),bl]
  rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def,BitVec.reduceToNat]; omega),s1]
  simp only [BitVec.reduceToNat]
  omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun
