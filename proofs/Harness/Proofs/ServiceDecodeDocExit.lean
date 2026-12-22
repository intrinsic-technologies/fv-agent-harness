import Harness.Proofs.ServiceDecodeDocParent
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
namespace Close

structure Base (s t : X86.State σ) (pc n i j d : Nat) (xs : Bytes) : Prop
    extends Core s t pc n j xs where
  fixed : Fixed s t.external n
  row : memLoad t.external (frameAt s 48) 64 = BitVec.ofNat 64 i
  next : memLoad t.external (frameAt s 64) 64 = BitVec.ofNat 64 (i+1)
  dep : gpr t 8 = BitVec.ofNat 64 d
  low : 0 < i
  high : i ≤ 65536
  more : d < 64

def WriteRow (i k : Nat) := SpanAt (cell i 4) 4 k ∨ SpanAt (cell i 16) 4 k

structure Closed (s t : X86.State σ) (n i j d : Nat) (xs : Bytes) : Prop
    extends Base s t (if d = 0 then 0x3755 else 0x367e) n i j d xs where
  rawReg : gpr t 2 = rawBase

structure Link (m : σ) (i next j : Nat) : Prop where
  nextField : field32 m (cell i 4) next
  stopField : field32 m (cell i 16) j

def Posted (s t u : X86.State σ) (n i j d a : Nat) (xs : Bytes) : Prop :=
  Closed s u n i j d xs ∧ Changed t.external u.external
    (fun k => WriteRow a k ∨ Moved s k) ∧ Link u.external a (i+1) j

def Restart (s : X86.State σ) (k : Nat) :=
  SpanAt (frameAt s 48) 8 k ∨ SpanAt (frameAt s 72) 8 k

def PushResult (s t : X86.State σ) (n i j d : Nat) (xs : Bytes) : Prop :=
  if d + 1 < 64 ∧ i < 65536 then
    ∃ u, Begin s u n (i+1) j (d+1) xs ∧
      Changed t.external u.external (fun k => Restart s k ∨ SpanAt (nest s d) 4 k) ∧
      field32 u.external (nest s d) i
  else ∃ u, ReplyDone s u []

def delimiter (kind : Nat) : UInt8 := if kind = 1 then 125 else 93

def PopResult (s t : X86.State σ) (n i j d a kind : Nat) (xs : Bytes) : Prop :=
  match ws xs with
  | [] => ∃ u, ReplyDone s u []
  | b::tail =>
    if b = 44 ∧ i < 65536 then
      ∃ u, Begin s u n (i+1) (skip j xs + 1) (d+1) tail ∧
        Changed t.external u.external (fun k => Restart s k ∨ Moved s k)
    else if b = delimiter kind then
      ∃ u, Posted s t u n i (skip j xs + 1) d a tail
    else ∃ u, ReplyDone s u []

def DoneResult (s t : X86.State σ) (n : Nat) (xs : Bytes) : Prop :=
  if ws xs = [] then
    ∃ u, Core s u 0x3784 n n [] ∧ Changed t.external u.external (Moved s)
  else ∃ u, ReplyDone s u []

end Close
end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
