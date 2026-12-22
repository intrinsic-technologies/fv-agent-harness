import Harness.Proofs.ServiceDecodeDocEntry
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
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

namespace Doc

namespace Atom

def destination (b : UInt8) :=
  if b = 34 then 0x3444 else
  if b = 91 then 0x339a else
  if b = 123 then 0x33b9 else
  if b = 102 ∨ b = 110 ∨ b = 116 then 0x33ca else
  if b = 45 then 0x348b else 0x3494

def branch (b : BitVec 32) :=
  if condHolds 14 (cmpSpec b 0x65) then
    if b == 0x22 then 0x3444 else if b == 0x2d then 0x348b else
      if !(b == 0x5b) then 0x3494 else 0x339a
  else if condHolds 15 (cmpSpec b 0x73) then
    if b == 0x74 then 0x33ca else if !(b == 0x7b) then 0x3494 else 0x33b9
  else if b == 0x66 then 0x33ca else if b == 0x6e then 0x33ca else 0x3494

omit [Bindings] in
theorem branch_byte : ∀ b : UInt8, branch (b.toBitVec.setWidth 32) = destination b := by
  decide +kernel

variable [Separate σ] [StackModel σ]

end Atom
end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
