import Harness.Proofs.ServiceDecodeProjectCalling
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

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

variable {items : List Item} {item : Item} {num : Nat}

namespace Projection

variable {tab : Table} {f : Fields.Index} {cnt : Nat} {total : BitVec 32}
variable {next : List Bytes} {out : List Item} {addr : Nat} {expected : Bytes}

variable {ch : UInt8}

omit [Bindings] in
theorem accepted : ∀ z : UInt8, idChar z =
    (if !decide ((z.toBitVec + 0xc6).toNat ≤ ((0xf5 : BitVec 8)).toNat) then true
     else if !decide (((z.toBitVec &&& 0xdf) + 0xa5).toNat ≤ ((0xe5 : BitVec 8)).toNat) then true
     else if z.toBitVec == 0x5f then true else (z.toBitVec.setWidth 32 == 0x2d)) := by
  decide +kernel

omit [Bindings] in
theorem shiftByte (x : Word) :
    (((x + (-58#64)).setWidth 32).setWidth 64).setWidth 8 = x.setWidth 8 + 0xc6 := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_setWidth_of_le _ (by decide),
    BitVec.setWidth_add _ _ (by decide)]
  rfl

omit [Bindings] in
theorem lowByte (x : Word) : ((x.setWidth 32).setWidth 64).setWidth 8 = x.setWidth 8 := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_setWidth_of_le _ (by decide)]

variable [Separate σ]

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
