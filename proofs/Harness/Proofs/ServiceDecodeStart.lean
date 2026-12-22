import Harness.Proofs.ServiceDecodeBind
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

abbrev idCount : Word := 0x1008a7744

structure Cleared (m : σ) : Prop where
  id : field32 m idCount 0
  admitted : field32 m admittedAddr 0

omit [Bindings] in
theorem lengthTest (x : BitVec 32) :
    ((((x.setWidth 64 + (-1#64)).setWidth 32).setWidth 64).setWidth 32).toNat ≤
      (0x3fffff : BitVec 32).toNat ↔ 0 < x.toNat ∧ x.toNat ≤ 4194304 := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq,BitVec.toNat_setWidth,
    BitVec.toNat_add,BitVec.toNat_setWidth]
  have := x.isLt
  rw [show (-1#64).toNat = 18446744073709551615 from rfl,
    show (0x3fffff : BitVec 32).toNat = 4194303 from rfl]
  omega

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Decode
