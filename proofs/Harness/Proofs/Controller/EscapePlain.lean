import Harness.Proofs.Controller.EscapeLiteral

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

omit [Bindings] in
theorem cmpByte (c v : UInt8) : (word32 c.toNat == word32 v.toNat) = decide (c = v) := by
  by_cases h : c = v
  · rw [h,decide_eq_true rfl,beq_self_eq_true]
  rw [decide_eq_false h]
  apply beq_eq_false_iff_ne.mpr
  intro eq
  have h' := congrArg BitVec.toNat eq
  rw [natWord32 (Nat.lt_trans c.toNat_lt (by decide)),
      natWord32 (Nat.lt_trans v.toNat_lt (by decide))] at h'
  exact h (UInt8.toNat_inj.mp h')

def plainStart (ch : UInt8) := if ch = 34 ∨ ch = 92 then 0xbfa else 0xc0f

theorem slashCheck (p : At img s 0xbf0 escapeSP) (f : Routines img ed)
    (value : dword s 0 = word32 ch.toNat) :
    ∃ t, Compiled.Cursor (escapeCode ed) s t (plainStart ch) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,fa⟩ := atbf0 (p.start f.escape)
  obtain ⟨b,pb,eb⟩ := atbf3 pa
  have slash : (word32 ch.toNat == 0x5c) = decide (ch = 92) := cmpByte ch 92
  rw [fa,value,slash] at pb
  unfold plainStart
  by_cases h : ch = 92
  · rw [ite_eq_left (Or.inr h)]
    rw [decide_eq_true h] at pb
    exact ⟨b,pb,eb.trans ea⟩
  rw [decide_eq_false h] at pb
  obtain ⟨c,pc,ec,fc⟩ := atbf5 pb
  obtain ⟨t,pt,et⟩ := atbf8 pc
  have q : (word32 ch.toNat == 0x22) = decide (ch = 34) := cmpByte ch 34
  have bval : dword b 0 = word32 ch.toNat := by rw [dword,eb,ea]; exact value
  rw [fc,bval,q] at pt
  refine ⟨t,?_,et.trans (ec.trans (eb.trans ea))⟩
  by_cases eq : ch = 34
  · rw [ite_eq_left (Or.inl eq)]; rw [decide_eq_true eq] at pt; exact pt
  · rw [ite_eq_right (by simp [eq,h])]; rw [decide_eq_false eq] at pt; exact pt

variable [Separate σ] [StackModel σ]

theorem plainByte (p : At img s 0xbf0 escapeSP) (f : Routines img ed) (r : Constants s ed)
    (value : dword s 0 = word32 ch.toNat) (src : Stable s (gpr s 3) [ch])
    (notCtrl : ¬ch.toNat < 32) (buf : Buffer s d) :
    ∃ t, Checked img s t escapeSP 0xc20 0xc3e d (Harness.escapeByte ch) := by
  obtain ⟨a,pa,ea⟩ := slashCheck p f value
  have prev := p.same pa ea
  have src' := src.move prev.delta
  rw [← ea] at src'
  have ok := prev.last
  rw [Harness.escapeByte,ite_eq_right notCtrl]
  unfold plainStart at ok
  by_cases h : ch = 34 ∨ ch = 92
  · rw [ite_eq_left h] at ok ⊢
    obtain ⟨t,pt⟩ := slashedByte ok f (r.move prev.delta) src' (unchanged buf pa.mem)
    exact ⟨t,pt.before prev ((Fixed.refl s).same ea)⟩
  · rw [ite_eq_right h] at ok ⊢
    obtain ⟨t,pt⟩ := directByte ok f src' (unchanged buf pa.mem)
    exact ⟨t,pt.before prev ((Fixed.refl s).same ea)⟩

end Writing

end JobChannel.Controller
