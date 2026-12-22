import Harness.Proofs.ServiceDecodeQuote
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

omit [Bindings] in
theorem quotedBudget (a : xs.length ≤ fuel) (b : xs.length ≤ n) (acc : Bytes) :
    quotedTail fuel xs acc = quotedTail n xs acc := by
  induction fuel generalizing xs n acc with
  | zero =>
    have e : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs; cases n <;> rfl
  | succ fuel ih =>
    cases xs with
    | nil => cases n <;> rfl
    | cons z rest =>
      rw [List.length_cons] at a b
      cases n with
      | zero => omega
      | succ n =>
        by_cases last : z = 34
        · subst z; rfl
        by_cases slash : z = 92
        · subst z
          simp only [quotedTail]
          cases he : escaped rest with
          | none => rfl
          | some chunk =>
            rcases chunk with ⟨bs,tail⟩
            rw [← ToolsArgs.escape_eq] at he
            have := (ToolsArgs.escape_safe he).2
            exact ih (by omega) (by omega) _
        simp only [quotedTail]
        split
        · rfl
        · exact ih (by omega) (by omega) _

omit [Bindings] in
theorem quotedString (enough : xs.length ≤ fuel) :
    quoteResult fuel (34::xs) = (ToolsArgs.string (34::xs)).result := by
  rw [ToolsArgs.string_eq,quotedField,show ws (34::xs) = 34::xs from rfl,
    quoteResult,ite_eq_left rfl,quotedBudget enough (Nat.le_refl _)]
  rfl

omit [Bindings] in
theorem providerString (valid : text (34::xs) = true) (enough : xs.length ≤ fuel) :
    Provider.next fuel (34::xs) =
      (quoteResult fuel (34::xs)).map (fun p => (Provider.Token.str p.1,p.2)) := by
  rw [Provider.next]
  have eq : quoteResult fuel (34::xs) = quotedTail fuel xs [] := rfl
  rw [← eq]
  cases h : quoteResult fuel (34::xs) with
  | none => rfl
  | some result =>
    rw [quotedString enough] at h
    obtain ⟨utf,_⟩ := ToolsArgs.string_utf8 valid h
    simp only [bind,Option.bind_some,utf,Option.map_some]
    rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode
