import Harness.Proofs.ServiceDecodeQuotePrefix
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

def unitResult (n : Nat) (xs : Bytes) :=
  if n = 0 ∨ (0xdc00 ≤ n ∧ n ≤ 0xdfff) then none
  else if 0xd800 ≤ n ∧ n ≤ 0xdbff then pairSuffix n xs
  else some (n,xs)

omit [Bindings] in
theorem scalarResult (xs : Bytes) :
    ToolsArgs.scalar xs = (hex4 xs).result.bind (fun p => unitResult p.1 p.2) := by
  unfold ToolsArgs.scalar
  cases (hex4 xs).result with
  | none => rfl
  | some p =>
    rcases p with ⟨n,ys⟩
    simp only [bind,Option.bind_some,unitResult]
    split
    · rfl
    split
    · cases ys with
      | nil => rfl
      | cons a ys =>
        by_cases h : a = 92
        · subst a
          cases ys with
          | nil => rfl
          | cons b tail =>
            by_cases e : b = 117
            · subst b; rfl
            · simp [pairSuffix,lowSuffix,e]
        · simp [pairSuffix,h]
    · rfl

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Decode
