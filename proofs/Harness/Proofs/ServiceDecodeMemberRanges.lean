import Harness.Proofs.ServiceDecodeDocMember
import Harness.Proofs.ServiceDecodeMemberQuote
import Harness.Proofs.ServiceDecodeDecimal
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

namespace Doc.Member

variable {names : List Bytes} {name key : Bytes} {parent idx fuel : Nat}

def Spill (s : X86.State σ) (l : Nat) :=
  (stackPtr s).toNat ≤ l+2048 ∧ l+488 < (stackPtr s).toNat

def Setup (s : X86.State σ) (j l : Nat) :=
  Spill s l ∨ SpanAt (frameAt s 224) 4 l ∨ SpanAt (frameAt s 120) 24 l ∨
    Moved s l ∨ SpanAt (frameAt s 64) 16 l ∨
    (0x1009e7770 + j ≤ l ∧ l < 0x100de7770)

omit [PhysicalMemory σ] [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem setupWrites (s : X86.State σ) : ∀ l, Setup s j l → Writes s i j l := by
  unfold Setup Spill Writes
  intro l h
  rcases h with h|h|h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))

theorem setupClear (args : ReplyArgs s) (e : l < 0x1009e7770+j)
    (high : l < 0x100de7770) : ¬ Setup s j l := by
  have := args.depth
  have := args.localNat 224 (by decide)
  have := args.localNat 120 (by decide)
  have := args.localNat 88 (by decide)
  have := args.localNat 64 (by decide)
  unfold Setup Spill Moved pos SpanAt
  omega

theorem priorKeep (p : Previous m j i idx names) (args : ReplyArgs s)
    (d : Changed m m' (Setup s j)) (bound : i ≤ 65536) (raw : j ≤ 4194304) :
    Previous m' j i idx names ∧ idx ≤ i := by
  induction p with
  | nil => exact ⟨.nil, Nat.le_refl _⟩
  | @cons r next key names lt row link _ ih =>
    obtain ⟨tail,lim⟩ := ih
    have small : r ≤ 65536 := by omega
    obtain ⟨u,cap,ptr,str⟩ := row.row
    have keep (o : Nat) (ho : o ≤ 16) :
        memLoad m' (cell r o) 32 = memLoad m (cell r o) 32 := by
      have := cell_nat small ho
      exact d.load _ _ (by omega) (fun a _ hi => setupClear args (by omega) (by omega))
    refine ⟨.cons lt ⟨u,cap,?_,?_⟩ ?_ tail,by omega⟩
    · rw [field32,keep 8 (by decide)]; exact ptr
    · have := str.hi
      have base : decoded.toNat = 0x1009e7770 := rfl
      have addr : (bump decoded u).toNat = 0x1009e7770+u := by
        have := str.lo
        rw [bump_nat _ _ (by omega),base]
      refine ⟨str.lo,str.hi,str.clean,d.bytes str.bytes ?_ ?_⟩
      · simp only [List.length_append,List.length_cons,List.length_nil]; omega
      · simp only [List.length_append,List.length_cons,List.length_nil]
        intro a _ hi; exact setupClear args (by omega) (by omega)
    · rw [field32,keep 4 (by decide)]; exact link

structure Probe (s t : X86.State σ) (pc i idx fuel : Nat) (key : Bytes) : Prop
    extends InReply s t pc 0 where
  ro : Constants s.external
  ptr : gpr t 10 = values
  table : gpr t 13 = values
  pos : gpr t 12 = BitVec.ofNat 64 idx
  counter : dword t 14 = BitVec.ofNat 32 fuel
  word : CText t.external (gpr t 15) key
  row : memLoad t.external (frameAt s 48) 64 = BitVec.ofNat 64 i
  bound : i ≤ 65536
  small : idx < i

end Doc.Member
end JobChannel.HTTPS.Agent.ServiceElf.Decode
