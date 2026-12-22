import Harness.Proofs.ServiceDecodeProjectState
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

omit [Bindings] in
theorem carry (x : BitVec 32) (cnt : Nat) :
    x - (0xffffffff + BitVec.ofNat 32 (decide (cnt < 1)).toNat) =
    x + BitVec.ofNat 32 (if cnt = 0 then 0 else 1) := by
  cases cnt with
  | zero =>
    rw [BitVec.sub_eq_add_neg]
    exact congrArg (fun z => x + z) (show -(0xffffffff + BitVec.ofNat 32 (decide (0 < 1)).toNat : BitVec 32) = BitVec.ofNat 32 0 by decide)
  | succ n =>
    rw [decide_eq_false (by omega : ¬n+1 < 1),BitVec.sub_eq_add_neg]
    exact congrArg (fun z => x + z) (show -(0xffffffff + BitVec.ofNat 32 false.toNat : BitVec 32) = BitVec.ofNat 32 1 by decide)

variable [Separate σ]

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
