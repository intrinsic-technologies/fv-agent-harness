import Harness.Proofs.ServiceDecodeDecimalOps
import Harness.Proofs.ServiceDecodeUtf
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

variable [Separate σ] [StackModel σ]

theorem InReply.reject (p : InReply s t 0x3fa6 0) : ∃ u, ReplyDone s u [] := by
  obtain ⟨a,ha,ga⟩ := x3fa6 (p.site bindingFound).start
  rw [BitVec.xor_self] at ga
  have pa := p.later ha (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨u,h,_⟩ := pa.done (bs := []) (by rw [dword,ga]; rfl) Resident.nil
  exact ⟨u,h⟩

namespace Number

structure Start (s t : X86.State σ) (i j : Nat) (xs : Bytes) : Prop
    extends InReply s t (if xs.head? = some 45 then 0x348b else 0x3494) 0 where
  rowPos : 0 < i
  rowMax : i ≤ 65536
  fit : j + xs.length ≤ 4194304
  src : Resident t.external (rawAt j) xs
  head : gpr t 0 = rawAt j
  last : gpr t 9 = rawAt (j+xs.length)
  ptr : memLoad t.external (frameAt s 88) 64 = rawAt j
  zero : gpr t 2 = 0
  base : gpr t 10 = values
  index : gpr t 15 = rowIndex i
  model : gpr t 13 = modelBase

def Writes (s : X86.State σ) (i k : Nat) :=
  SpanAt (frameAt s 88) 8 k ∨ SpanAt (frameAt s 56) 8 k ∨ SpanAt (cell i 0) 4 k

structure Finish (s t u : X86.State σ) (i j k : Nat) : Prop where
  delta : Changed t.external u.external (Writes s i)
  ptr : memLoad u.external (frameAt s 88) 64 = rawAt j
  head : gpr u 0 = rawAt j
  keep : ∀ r, r = 1 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 13 ∨ r = 14 ∨ r = 15 →
    gpr u r = gpr t r
  exit : (InReply s u 0x3602 0 ∧ dword u 7 = BitVec.ofNat 32 k) ∨
    (InReply s u 0x365c 0 ∧ gpr u 0 = gpr t 9 ∧ field32 u.external (cell i 0) k ∧
      gpr u 8 = memLoad u.external (frameAt s 72) 64)

end Number
end JobChannel.HTTPS.Agent.ServiceElf.Decode
