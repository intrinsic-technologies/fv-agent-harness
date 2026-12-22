import Harness.Proofs.ServiceDecodeProjectRootState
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
variable {tab : Table} {f : Fields.Index}

variable [Separate σ] [StackModel σ]

omit [StackModel σ] [Separate σ] [Bindings] in
theorem maskBounds (x : BitVec 32) :
    (!decide ((x - 1).toNat ≤ 510)) = !decide (0 < x.toNat ∧ x.toNat ≤ 511) := by
  rw [BitVec.toNat_sub,show (1 : BitVec 32).toNat = 1 by rfl]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

def HasMask (f : Fields.Index) := 0 < f.bits.toNat ∧ f.bits.toNat ≤ 511

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
