import Harness.Proofs.ServiceDecodeDocEntry
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 500000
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
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

namespace Doc

def nest (s : X86.State σ) (d : Nat) := slotSP s 1 +
  (BitVec.ofNat 64 d <<< (2 : Nat)) + (-480#64)

variable {d kind : Nat}

theorem nestNat (args : ReplyArgs s) (le : d < 64) :
    (nest s d).toNat = (stackPtr s).toNat - 488 + d*4 := by
  have := args.depth
  have := args.room.2
  have addr : nest s d = frameAt s 480 + (BitVec.ofNat 64 d <<< (2 : Nat)) := by
    rw [nest,BitVec.add_assoc,BitVec.add_comm _ (-480#64),← BitVec.add_assoc]; rfl
  rw [addr,BitVec.toNat_add,args.localNat 480 (by decide),BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

theorem nestArea (args : ReplyArgs s) (le : d < 64) : Area (nest s d) 4 := by
  have := args.depth
  have := args.room.2
  exact .inr (.inl (by rw [nestNat args le]; omega))

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] [PhysicalMemory σ] in
theorem nestPrev (s : X86.State σ) (d : Nat) : slotSP s 1 +
    (BitVec.ofNat 64 (d+1) <<< (2 : Nat)) + (-484#64) = nest s d := by
  rw [nest,BitVec.shiftLeft_eq_mul_twoPow,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_add,
    BitVec.add_mul,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
  rfl

variable [Separate σ]

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
