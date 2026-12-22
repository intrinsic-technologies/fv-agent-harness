import Harness.Proofs.ServiceHistoryMessage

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

variable {cmd : Call}

section
omit [Bindings]

theorem tableIndex (tool : Tool) :
    (0x10002e040 : Word) + (word tool.tag.toNat <<< (3 : Nat)) + 0 = tablePtr tool := by
  cases tool <;> decide

theorem indexScale (i : Nat) : word i <<< (6 : Nat) = word (64*i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 6 = BitVec.ofNat 64 64 from rfl]
  unfold Controller.word
  rw [← BitVec.ofNat_mul,Nat.mul_comm]

theorem idScale (i : Nat) : word i + (word i <<< (6 : Nat)) = word (65*i) := by
  rw [indexScale]
  unfold Controller.word
  rw [← BitVec.ofNat_add,show i+64*i = 65*i by omega]

theorem smallName (tool : Tool) : (literal tool.name).length < 2^32 := by
  cases tool <;> decide

theorem tagSmall (it : Item) : tag it < 2^32 := by
  cases it with
  | message => change 7 < 2^32; decide
  | call c => change c.tool.tag.toNat < 2^32; have := c.tool.tag.toNat_lt; omega

end

variable [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
