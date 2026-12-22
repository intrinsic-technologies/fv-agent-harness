import Kernel.Proofs.UserFaultDebug
import Kernel.Proofs.Effects
import Kernel.Proofs.UserInstrReplay
import Kernel.Proofs.UserRunWrapper

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {i : Fin 16} {s t u v : BusCpu} {a : PlatformState} {e : PlatformEnv}
  {m n : Ram} {es : Events} {cpu : X86.State Ram}

def debugged (s : BusCpu) : BusCpu :=
  UserFault.debugSuccess (resetStepFields s) s.Branch_Taken

def fetchInput (s : BusCpu) : BusCpu := decoderInput (debugged s)

def debugException (s : BusCpu) : BusCpu := UserFault.debugFault (resetStepFields s)

theorem fetchInput_perturb (s : BusCpu) (st : UInt8) (m : Ram) (es : Events) :
    fetchInput (UserInstr.perturb s st m es) = UserInstr.perturb (fetchInput s) st m es := rfl

theorem fetchInput_flags (s : BusCpu) :
    (fetchInput s).RFLAGS = X86.Runtime.setSlice s.RFLAGS 16 1 0 := rfl

theorem fetchInput_bit (s : BusCpu) (j : Nat) (ne : j ≠ 16) :
    (fetchInput s).RFLAGS.extractLsb' j 1 = s.RFLAGS.extractLsb' j 1 := by
  rw [fetchInput_flags]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have zero : k = 0 := by omega
  subst k
  simp only [BitVec.getLsbD_extractLsb',Nat.add_zero,getLsbD_setSlice_one _ _ _ _ ne]

theorem fetchInput_post (h : UserInstr.Post i (UserInstr.ramCpu (fetchInput s)) t) :
    UserInstr.Post i (UserInstr.ramCpu s) t :=
  ⟨h.system,h.masked.trans (fetchInput_bit s 9 (by decide)),h.control,
    h.frame,h.reads,h.writes,h.uart,h.stores⟩

theorem debugException_post (s : BusCpu) (user : s.CPL = 3) (uart : s.external.writesRev = [])
    (stores : s.external.storesRev = []) : UserInstr.Post i (UserInstr.ramCpu s) (debugException s) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,.inl user,
    fun _ _ => rfl,(NoPort.same (xs := s.traceEventsRev)).empty.1,
    (NoPort.same (xs := s.traceEventsRev)).empty.2,uart,?_⟩
  intro x hit
  change x ∈ s.external.storesRev at hit
  rw [stores] at hit
  contradiction

theorem debugException_replay (s : BusCpu) (st : UInt8) (m : Ram) (es : Events) :
    UserInstr.ReplayWith es (debugException s) (debugException (UserInstr.perturb s st m es))
      s.external.ram m :=
  ⟨rfl,rfl,rfl,rfl,fun _ agree => agree⟩

theorem normal_post (s : BusCpu) (h : UserInstr.Post i cpu t)
    (branch : t.CPL = 0 → t.Branch_Taken = true) :
    UserInstr.Post i cpu (normalExit s t) := by
  have control : t.CPL = 3 ∨ (t.CPL = 0 ∧ KernelGate Kernel.Spec.PinnedKernel.pinnedKernel (finishStep t).RIP) := by
    rcases h.control with ring | ⟨kernel,gate⟩
    · exact .inl ring
    · refine .inr ⟨kernel,?_⟩
      simpa only [finishStep,branch kernel,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
        using gate
  unfold normalExit
  split <;> exact ⟨h.system,h.masked,control,h.frame,h.reads,h.writes,h.uart,h.stores⟩

theorem fault_post (s : BusCpu) (h : UserInstr.Post i cpu t) :
    UserInstr.Post i cpu (faultExit s t) := by
  unfold faultExit
  split <;> exact ⟨h.system,h.masked,h.control,h.frame,h.reads,h.writes,h.uart,h.stores⟩

theorem normal_replay (s v : BusCpu)
    (shadow : v.Event_Blocked.MOVSS_BLOCKING = s.Event_Blocked.MOVSS_BLOCKING)
    (h : UserInstr.ReplayWith es t u m n) :
    UserInstr.ReplayWith es (normalExit s t) (normalExit v u) m n := by
  have eq := congrArg (normalExit s) h.cpu
  unfold normalExit at eq ⊢
  rw [shadow]
  split <;> rename_i cond
  · rw [ite_eq_left cond,ite_eq_left cond] at eq
    exact ⟨h.trace,eq,h.uart,h.stores,h.bytes⟩
  · rw [ite_eq_right cond,ite_eq_right cond] at eq
    exact ⟨h.trace,eq,h.uart,h.stores,h.bytes⟩

theorem fault_replay (s v : BusCpu)
    (shadow : v.Event_Blocked.MOVSS_BLOCKING = s.Event_Blocked.MOVSS_BLOCKING)
    (h : UserInstr.ReplayWith es t u m n) :
    UserInstr.ReplayWith es (faultExit s t) (faultExit v u) m n := by
  have eq := congrArg (faultExit s) h.cpu
  unfold faultExit at eq ⊢
  rw [shadow]
  split <;> rename_i cond
  · rw [ite_eq_left cond,ite_eq_left cond] at eq
    exact ⟨h.trace,eq,h.uart,h.stores,h.bytes⟩
  · rw [ite_eq_right cond,ite_eq_right cond] at eq
    exact ⟨h.trace,eq,h.uart,h.stores,h.bytes⟩

theorem normal_controls (s : BusCpu) (h : UserInstr.Controls v t) :
    UserInstr.Controls v (normalExit s t) := by
  unfold normalExit
  split <;> exact ⟨h.pat,h.deft,h.fixed,h.base,h.mask,h.vmx,h.backed,h.nmi⟩

theorem fault_controls (s : BusCpu) (h : UserInstr.Controls v t) :
    UserInstr.Controls v (faultExit s t) := by
  unfold faultExit
  split <;> exact ⟨h.pat,h.deft,h.fixed,h.base,h.mask,h.vmx,h.backed,h.nmi⟩

end Kernel.Proofs.Direct.UserRun
