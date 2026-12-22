import Kernel.Proofs.FlowCertAdminPublish
import X86Proofs.Core.Operand

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure Accepted (m : Ram) (a : Addr) (h : Nat) : Prop where
  ident : memLoad m a 16 = BitVec.ofNat 16 h
  status : memLoad m (a+2) 8 = 0
  flags : memLoad m (a+3) 8 = 1
  extended : memLoad m (a+4) 16 = 0

variable {m n : Ram} {a : Addr} {h code : Nat} {i : Ena.Input}

theorem Accepted.clean (ok : Accepted m a h) (_hh : h < 13) (fit : code < 256)
    (ident : memLoad m a 16 = BitVec.ofNat 16 ((h + (if i.badCommandId then 1 else 0)) % 4096))
    (status : memLoad m (a+2) 8 = BitVec.ofNat 8 code)
    (flags : memLoad m (a+3) 8 =
      BitVec.ofNat 8 ((if i.badAdminPhase then 0 else 1) + (if i.badAdminFlags then 2 else 0)))
    (extended : memLoad m (a+4) 16 = BitVec.ofNat 16 i.adminExtended.toNat) :
    rejected i code = false := by
  have id_eq := congrArg BitVec.toNat (ok.ident.symm.trans ident)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat] at id_eq
  have goodId : i.badCommandId = false := by
    cases bad : i.badCommandId
    · rfl
    · rw [bad,ite_eq_left rfl] at id_eq
      omega
  have result := congrArg BitVec.toNat (status.symm.trans ok.status)
  change code % 256 = 0 at result
  rw [Nat.mod_eq_of_lt fit] at result
  have ext := congrArg BitVec.toNat (extended.symm.trans ok.extended)
  have bound : i.adminExtended.toNat < 2^16 := i.adminExtended.toBitVec.isLt
  change i.adminExtended.toNat % 2^16 = 0 at ext
  rw [Nat.mod_eq_of_lt bound] at ext
  have mask := flags.symm.trans ok.flags
  have both : i.badAdminPhase = false ∧ i.badAdminFlags = false := by
    cases phase : i.badAdminPhase <;> cases flag : i.badAdminFlags <;>
      simp [phase,flag] at mask ⊢
  simp [rejected,goodId,both.1,both.2,ext,result]

end Kernel.Proofs.Direct.NicAdmin
