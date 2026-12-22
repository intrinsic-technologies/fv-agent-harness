import Kernel.Proofs.RunNmiCanonical
import X86Proofs.Instructions.Branch.Form

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.maxSteps 500

def next (ip : Addr) (size : Nat) : Addr :=
  BitVec.add (BitVec.add ip 1#64) (BitVec.ofNat 64 (size / 8))

def target {size : Nat} (ip : Addr) (disp : BitVec size) : Addr :=
  BitVec.add (next ip size) (disp.signExtend 64)

theorem relative {size : Nat} (ip : Addr) (low : ip.toNat < 2^46)
    (disp : BitVec size) (width : size = 8 ∨ size = 32) :
    Is_Canonical_Wrt_Position (target ip disp) 48 = .ok true := by
  rw [RunNmi.canonical48]
  change ip < (70368744177664 : Addr) at low
  change target ip disp < (140737488355328 : Addr) ∨
    (18446603336221196288 : Addr) ≤ target ip disp
  rcases width with rfl | rfl
  · change ip + 1 + 1 + disp.signExtend 64 < 140737488355328#64 ∨
      18446603336221196288#64 ≤ ip + 1 + 1 + disp.signExtend 64
    bv_kernel
  · change ip + 1 + 4 + disp.signExtend 64 < 140737488355328#64 ∨
      18446603336221196288#64 ≤ ip + 1 + 4 + disp.signExtend 64
    bv_kernel

variable [inst : Bindings] {u v : BusCpu} {c : Instruction_Context} {ip : Addr}

theorem checked (m : Walk.Machine inst v) (flat : FlatCode64 v.CS)
    (endIP off : Addr) (ok : Is_Canonical_Wrt_Position (BitVec.add endIP off) 48 = .ok true) :
    (Check_New_RIP v.CS (BitVec.add endIP off)).run (withNextIP v endIP) =
      (.ok (),withNextIP v endIP) :=
  RunNmi.check (m.transfer (t := withNextIP v endIP) rfl) flat (RunNmi.canonical_of_48 _ ok)

theorem conditional (m : Walk.Machine inst v) (flat : FlatCode64 v.CS)
    (c : Instruction_Context) (cc : BitVec 4) (endIP off : Addr)
    (ok : Is_Canonical_Wrt_Position (BitVec.add endIP off) 48 = .ok true) :
    (do Next_IP.assign endIP
        X86.Instructions.Operations.Jcc 64 c cc off : Runtime.SpecM X86.Exception BusCpu Unit).run v =
      (.ok (),branchState v (condHolds cc (StatusFlags.ofRFLAGS v.RFLAGS)) endIP
        (BitVec.add endIP off)) := by
  refine (specM_bind_run _ _ (s := v) (t := withNextIP v endIP) (value := ()) rfl).trans ?_
  refine (jcc_operation (withNextIP v endIP) c cc off (in64BitMode_of_flatCode64 flat m.lma)
    (fun _ => checked m flat endIP off ok)).trans ?_
  rw [show (withNextIP v endIP).RFLAGS = v.RFLAGS from rfl]
  unfold branchState
  cases condHolds cc (StatusFlags.ofRFLAGS v.RFLAGS) <;> rfl

theorem unconditional (m : Walk.Machine inst v) (flat : FlatCode64 v.CS) (user : v.CPL = 3)
    (c : Instruction_Context) (endIP off : Addr)
    (ok : Is_Canonical_Wrt_Position (BitVec.add endIP off) 48 = .ok true) :
    (do Next_IP.assign endIP
        X86.Instructions.Operations.JMP_NEAR 64 c off false false :
        Runtime.SpecM X86.Exception BusCpu Unit).run v =
      (.ok (),jumpState v endIP (BitVec.add endIP off)) := by
  have range : 0 ≤ v.CPL ∧ v.CPL ≤ 3 := by rw [user]; decide
  have cet : Prelude.CR4.ControlFlowEnforcementDisabled v.CR4 := by rw [m.cr4]; exact ⟨rfl⟩
  have hend := isEndBranchEnabledAndNotSuppressed_run_of_cet
    (jumpState v endIP (BitVec.add endIP off)) range cet
  refine (specM_bind_run _ _ (s := v) (t := withNextIP v endIP) (value := ()) rfl).trans ?_
  unfold X86.Instructions.Operations.JMP_NEAR
  refine (specM_bind_run _ _ (s := withNextIP v endIP) (value := ()) rfl).trans ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (get : Runtime.SpecM X86.Exception BusCpu BusCpu) _
    (s := withNextIP v endIP) rfl).trans ?_
  refine (specM_bind_run _ _ (signExtend64_run off _)).trans ?_
  refine (specM_bind_run _ _ (relativeBranchWrap_run (withNextIP v endIP) _ _
    (in64BitMode_of_flatCode64 flat m.lma))).trans ?_
  refine (specM_bind_run (get : Runtime.SpecM X86.Exception BusCpu BusCpu) _
    (s := withNextIP v endIP) rfl).trans ?_
  refine (specM_bind_run _ _ (checked m flat endIP off ok)).trans ?_
  refine (specM_bind_run _ _ (s := withNextIP v endIP)
    (t := jumpState v endIP (BitVec.add endIP off)) (value := ()) rfl).trans ?_
  refine (specM_bind_run (get : Runtime.SpecM X86.Exception BusCpu BusCpu) _
    (s := jumpState v endIP (BitVec.add endIP off)) rfl).trans ?_
  refine (specM_bind_run _ _ hend).trans ?_
  rfl

end Kernel.Proofs.Direct.UserInstr.Branch
