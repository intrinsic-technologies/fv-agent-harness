import Harness.Proofs.HighTextFieldEscape

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
open Transport (CertWalk ProtectedWalk SafeReturn)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {stop pc : Nat} {p : Word} {allow : Bool} {r : Option Bytes} {ch : UInt8}

variable [StackModel σ] [Separate σ]

theorem advanced (h : Run s t 0x2abe stop (n+1) k allow xs) (value : octet t 1 = ch.toBitVec) :
    Outcome s stop n (k+1) allow (advance ch xs) := by
  obtain ⟨a,pa,ga,fa⟩ := step2abe (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2ac1 pa
  rw [fa,value] at pb
  change PrivateCursor code t b (if decide (ch.toNat < 32) then 0x2bb5 else 0x2ac7) at pb
  have next := h.same pb (gb.trans ga)
  unfold advance
  by_cases small : ch.toNat < 32
  · rw [decide_eq_true small] at next
    rw [ite_eq_left small]
    exact next.fail
  rw [ite_eq_right small]
  rw [decide_eq_false small] at next
  have ok := checkLimit next (ch := ch) (by rw [octet,gb,ga]; exact value)
  rw [ite_eq_right (Nat.succ_ne_zero n),Nat.add_sub_cancel] at ok
  obtain ⟨c,hc,vc⟩ := ok
  obtain ⟨d,pd,gd,fd⟩ := step2ad3 (PrivateCursor.start hc.toSite)
  obtain ⟨u,pu,gu⟩ := step2ad6 pd
  rw [fd,vc,show (ch.toBitVec == 92) = decide (ch = 92) from
    (by decide +kernel : ∀ b : UInt8, (b.toBitVec == 92) = decide (b = 92)) ch] at pu
  have run := hc.same pu (gu.trans gd)
  by_cases slash : ch = 92
  · rw [decide_eq_true slash] at run
    rw [ite_eq_left slash]
    exact escapeSlash run
  · rw [decide_eq_false slash] at run
    rw [ite_eq_right slash]
    exact restart run

omit [Separate σ] in
theorem exhausted (h : Run s t 0x2abe stop 0 k allow xs) (value : octet t 1 = ch.toBitVec) :
    BothResult s stop none := by
  obtain ⟨a,pa,ga,fa⟩ := step2abe (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2ac1 pa
  rw [fa,value] at pb
  have next := h.same pb (gb.trans ga)
  split at next
  · exact next.fail
  have ok := checkLimit next (ch := ch) (by rw [octet,gb,ga]; exact value)
  rw [ite_eq_left rfl] at ok
  obtain ⟨_,hu,z⟩ := ok
  exact fail hu z

theorem loop (h : Restart s stop n k allow xs) : BothResult s stop (tail n k allow xs) := by
  induction n generalizing k xs with
  | _ =>
    unfold Restart at h
    cases xs with
    | nil => rw [tail_nil]; exact h
    | cons ch xs =>
      rw [ite_eq_right (by simp)] at h
      obtain ⟨t,ht,len⟩ := h
      obtain ⟨a,ha,value⟩ := fetch ht len
      obtain ⟨b,pb,gb,fb⟩ := step2ab5 (PrivateCursor.start ha.toSite)
      obtain ⟨c,pc,gc⟩ := step2ab8 pb
      rw [fb,value,show (ch.toBitVec == 34) = decide (ch = 34) from
        (by decide +kernel : ∀ b : UInt8, (b.toBitVec == 34) = decide (b = 34)) ch] at pc
      have next := ha.same pc (gc.trans gb)
      by_cases quote : ch = 34
      · rw [decide_eq_true quote] at next
        rw [quote,tail_quote]
        exact closed next
      rw [decide_eq_false quote] at next
      have byte : octet c 1 = ch.toBitVec := by rw [octet,gc,gb]; exact value
      first
      | rw [tail_zero quote]; exact exhausted next byte
      | have step := advanced next byte
        rw [tail_step quote]
        cases eq : advance ch xs with
        | none => rw [eq] at step; exact step
        | some pair =>
          rw [eq] at step
          rename_i n ih
          exact ih step

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field.Checked
