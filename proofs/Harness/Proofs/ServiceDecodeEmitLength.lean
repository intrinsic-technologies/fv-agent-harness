import Harness.Proofs.ServiceDecodeEmitMemory
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {n : Nat}

structure InRecord (s t : X86.State σ) (m : σ) (pc : Nat) (bs : Bytes) (i : Nat) : Prop
    extends Emitting s t m pc bs (rowIndex i) where
  index : gpr t 13 = BitVec.ofNat 64 i
  ptr : gpr t 15 = outPtr bs

omit [Bindings] in
theorem lengthDigit (small : n < 2^32) (k : Nat) :
    (((BitVec.ofNat 32 n >>> k).setWidth 64).setWidth 8) = (n/2^k).toUInt8.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight,u32_nat small,Nat.shiftRight_eq_div_pow]
  rfl

variable [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Decode
