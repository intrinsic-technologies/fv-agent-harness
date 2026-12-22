import Harness.Proofs.ServiceDecodeDocStack

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s : X86.State σ} {i j k d : Nat}

theorem Keep.moved (args : ReplyArgs s) (i j d : Nat) (hi : i ≤ 65537) (fit : j ≤ 4194304) :
    Keep s i j d (Moved s) := by
  have := args.depth
  have := args.localNat 88 (by decide)
  constructor
  · unfold Protected Moved pos SpanAt
    intros; omega
  · intro a _ ha
    have := nestNat args ha
    unfold Moved pos SpanAt
    intros; omega

theorem Keep.member (args : ReplyArgs s) (hi : i ≤ 65536) (fit : j ≤ 4194304)
    (le : j ≤ k) (d : Nat) : Keep s i j d (Member.Writes s i k) := by
  have := args.depth
  have := args.localNat 224 (by decide)
  have := args.localNat 120 (by decide)
  have := args.localNat 88 (by decide)
  have := args.localNat 64 (by decide)
  have := cell_nat (k := 8) hi (by decide)
  constructor
  · unfold Protected Member.Writes Moved pos SpanAt
    intros; omega
  · intro a _ ha
    have := nestNat args ha
    unfold Member.Writes Moved pos SpanAt
    intros; omega

theorem Keep.atom (args : ReplyArgs s) (hi : i ≤ 65536) (fit : j ≤ 4194304) (d : Nat) :
    KeepKey s i j d (Atom.Updated s i j) := by
  have := args.depth
  have := args.localNat 104 (by decide)
  have := args.localNat 88 (by decide)
  have := args.localNat 64 (by decide)
  have := args.localNat 56 (by decide)
  have := cell_nat (k := 0) hi (by decide)
  have := cell_nat (k := 8) hi (by decide)
  have := cell_nat (k := 12) hi (by decide)
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold Protected Atom.Updated Atom.Marked Atom.Writes Atom.QuoteWrite Moved pos SpanAt
    intros; omega
  · intro a _ ha
    have := nestNat args ha
    unfold Atom.Updated Atom.Marked Atom.Writes Atom.QuoteWrite Moved pos SpanAt
    intros; omega
  · unfold Atom.Updated Atom.Marked Atom.Writes Atom.QuoteWrite Moved pos SpanAt
    intros; omega

theorem Keep.push (args : ReplyArgs s) (hi : i ≤ 65536) (fit : j ≤ 4194304) (le : d < 64) :
    Keep s (i+1) j d (fun k => Close.Restart s k ∨ SpanAt (nest s d) 4 k) := by
  have := args.depth
  have := args.localNat 48 (by decide)
  have := args.localNat 72 (by decide)
  have := nestNat args le
  constructor
  · unfold Protected Close.Restart SpanAt
    intros; omega
  · intro a lt ha
    have := nestNat args ha
    unfold Close.Restart SpanAt
    intros; omega

theorem Keep.comma (args : ReplyArgs s) (hi : i ≤ 65537) (fit : j ≤ 4194304) (d : Nat) :
    Keep s i j d (fun k => Close.Restart s k ∨ Moved s k) := by
  have := args.depth
  have := args.localNat 48 (by decide)
  have := args.localNat 72 (by decide)
  have := args.localNat 88 (by decide)
  constructor
  · unfold Protected Close.Restart Moved pos SpanAt
    intros; omega
  · intro a _ ha
    have := nestNat args ha
    unfold Close.Restart Moved pos SpanAt
    intros; omega

theorem Keep.closed (args : ReplyArgs s) (hi : i ≤ 65536) (fit : j ≤ 4194304) (d : Nat) :
    KeepKey s i j d (fun k => Close.WriteRow i k ∨ Moved s k) ∧
    (∀ k, Protected (i+1) 65537 j k → ¬ (Close.WriteRow i k ∨ Moved s k)) ∧
    (∀ k, SpanAt (cell i 0) 4 k ∨ SpanAt (cell i 12) 4 k ∨ (0x1009e7770 ≤ k ∧ k < 0x1009e7770+j) →
      ¬ (Close.WriteRow i k ∨ Moved s k)) := by
  have := args.depth
  have := args.localNat 88 (by decide)
  have := cell_nat (k := 0) hi (by decide)
  have := cell_nat (k := 4) hi (by decide)
  have := cell_nat (k := 8) hi (by decide)
  have := cell_nat (k := 12) hi (by decide)
  have := cell_nat (k := 16) hi (by decide)
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_,?_⟩
  · unfold Protected Close.WriteRow Moved pos SpanAt
    intros; omega
  · intro a _ ha
    have := nestNat args ha
    unfold Close.WriteRow Moved pos SpanAt
    intros; omega
  · unfold Close.WriteRow Moved pos SpanAt
    intros; omega
  · unfold Protected Close.WriteRow Moved pos SpanAt
    intros; omega
  · unfold Close.WriteRow Moved pos SpanAt
    intros; omega

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
