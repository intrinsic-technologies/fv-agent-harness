import Kernel.Proofs.RunNmiCanonical
import Kernel.Proofs.UserAccessLinear

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def Canonical (ip : Addr) : Prop := Is_Canonical_Wrt_Position ip 48 = .ok true

def ResumeOK (s t : BusCpu) : Prop :=
  Canonical s.RIP → Canonical (finishStep t).RIP

variable {s t : BusCpu} {ip : Addr}

theorem Canonical.next (low : ip.toNat < 2^46) {k : Nat} (hk : k ≤ 15) :
    Canonical (ip + BitVec.ofNat 64 k) := by
  apply (RunNmi.canonical48 _).mpr
  left
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _)
    (by have h := Nat.mod_le k (2^64); omega)

theorem ResumeOK.straight (same : t.RIP = s.RIP) (next : Canonical t.Next_IP) :
    ResumeOK s t := by
  intro old
  unfold finishStep
  dsimp only
  split
  · exact next
  · exact same.symm ▸ old

theorem ResumeOK.taken (branch : t.Branch_Taken = true) (target : Canonical t.RIP) :
    ResumeOK s t := by
  intro _
  simp only [finishStep,branch,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  exact target

variable [inst : Bindings]

theorem check_target (m : Walk.Machine inst s) {cs : Segment} (flat : FlatCode64 cs)
    (ip : Addr) :
    (Check_New_RIP cs ip).run s =
      (if UserAccess.canonical48 ip then .ok () else .error (.raised (.Exception_Info ⟨GP_Exception,0,0⟩)),s) := by
  have can := (isCanonicalWrtPagingMode_zero_run s ip true).trans
    (UserAccess.canonical m ip 1 (by decide) true)
  unfold UserAccess.endpoints at can
  rw [BitVec.add_sub_cancel] at can
  unfold Check_New_RIP
  spec_bind_with (flat.1 s m.lma)
  spec_bind_with can
  cases UserAccess.canonical48 ip <;> rfl

end Kernel.Proofs.Direct.UserInstr
