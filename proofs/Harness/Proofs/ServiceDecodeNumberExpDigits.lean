import Harness.Proofs.ServiceDecodeNumberDigits

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Number
open _root_.JobChannel.Harness
open Provider (digitByte)
variable {xs ys zs ds : Bytes} {n k : Nat} {neg nz frac : Bool} {c : UInt8}
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsArgs (slotSP)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v w : X86.State σ} {i j pc next a stop : Nat} {b : UInt8} {z : Word}
variable [Separate σ] [StackModel σ]

omit [Bindings] in
theorem countSub (bound : j+n ≤ 4194304) :
    (rawAt (j+n)).setWidth 32 - (rawAt j).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub,BitVec.toNat_setWidth,rawAt_nat (i := j) (by omega),
    BitVec.toNat_setWidth,rawAt_nat bound,BitVec.toNat_ofNat]
  omega

omit [Bindings] in
theorem countEq (bound : j+n ≤ 4194304) :
    ((rawAt (j+n)).setWidth 32 == (rawAt j).setWidth 32) = decide (n = 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h
    have eq := countSub bound
    rw [h,BitVec.sub_self] at eq
    have a := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at a
    omega
  · intro h; subst n; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Number
