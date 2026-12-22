import Harness.Proofs.ServiceHistoryLoopResult

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

variable {items todo : List Item} {it : Item} {slots : List Nat}
open JobChannel.Controller (natWord successor)

omit [Bindings] in
theorem nextRecord (i : Nat) : actionPtr i + 12 + 16 = actionPtr (i+1) + 12 := by
  rw [actionPtr,actionPtr,Nat.mul_succ,bump_add,BitVec.add_assoc,BitVec.add_comm (12 : Word),
    ← BitVec.add_assoc]; rfl

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
