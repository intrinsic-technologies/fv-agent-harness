import Harness.Proofs.ServiceDecodeProjectChar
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

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem textTail (src : CText m x (ch :: xs)) : CText m (x + 1) xs := by
  have := src.lo
  have hi := src.hi
  rw [List.length_cons] at hi
  have := bump_nat x 1 (by omega)
  change (x+1).toNat = x.toNat+1 at this
  refine ⟨by omega,by omega,fun bad => src.clean (List.mem_cons.mpr (.inr bad)),?_⟩
  have data : Resident m x ([ch] ++ (xs ++ [0])) := src.bytes
  exact data.tail

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem textByte (src : CText m x (ch :: xs)) : memLoad m x 8 = ch.toBitVec := by
  have b := resident8 src.bytes 0 (by simp)
  rw [bump_zero] at b
  exact b

variable [Separate σ] [StackModel σ]

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
