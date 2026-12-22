import Harness.Proofs.ServiceDecodeQuoteLoop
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
open _root_.JobChannel.Harness.Tools
open ToolsArgs (hex4 HexResult escapeByte encodeScalar stringLoop)
variable {b z : UInt8} {out tail left : Bytes} {fuel : Nat} {y : Word}

def extByte (b : UInt8) : Word := b.toBitVec.setWidth 64

omit [Bindings] in
theorem ext_eq (b : UInt8) : (b.toBitVec.setWidth 32).setWidth 64 = extByte b := by
  exact (show ∀ x : UInt8, (x.toBitVec.setWidth 32).setWidth 64 = extByte x by decide) b

omit [Bindings] in
theorem ext_low (b : UInt8) : (extByte b).setWidth 8 = b.toBitVec := by
  exact (show ∀ x : UInt8, (extByte x).setWidth 8 = x.toBitVec by decide) b

omit [Bindings] in
theorem eqExt (b n : UInt8) : ((extByte b).setWidth 32 == n.toBitVec.setWidth 32) = decide (b = n) := by
  rw [extByte,BitVec.setWidth_setWidth_of_le _ (by decide)]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h
    have q := congrArg (BitVec.setWidth 8) h
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32),BitVec.setWidth_eq] at q
    exact UInt8.toBitVec_inj.mp q
  · intro h; rw [h]

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Decode
