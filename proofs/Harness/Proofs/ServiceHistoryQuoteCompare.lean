import Harness.Proofs.ServiceHistoryQuoteDigits

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {stop pc : Nat} {p : Word} {pat raw : Bytes} {r : Option Bytes} {ch : UInt8}

open _root_.JobChannel.Harness

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem eatAppend (xs a b : Bytes) :
    eat xs (a ++ b) = (eat xs a).bind (fun ys => eat ys b) := by
  cases e : eat xs a with
  | none =>
    cases f : eat xs (a ++ b) with
    | none => rfl
    | some zs =>
      have ea := (eat_iff.mp f).trans (List.append_assoc ..)
      rw [eat_iff.mpr ea] at e
      contradiction
  | some ys =>
    have iff (zs : Bytes) : eat xs (a ++ b) = some zs ↔ eat ys b = some zs := by
      rw [eat_iff,eat_iff,eat_iff.mp e,List.append_assoc,List.append_cancel_left_eq]
    change eat xs (a ++ b) = eat ys b
    cases f : eat ys b with
    | none =>
      cases q : eat xs (a ++ b) with
      | none => rfl
      | some zs => rw [(iff zs).mp q] at f; contradiction
    | some zs => exact (iff zs).mpr f

def Outcome (s : X86.State σ) (stop i : Nat) (raw : Bytes) : Option Bytes → Prop
  | none => Result s stop none
  | some ys => ∃ t, Run s t 0x3011 stop i raw ys

variable [StackModel σ] [Separate σ]

theorem compareLocal (h : Run s t 0x3008 stop i raw xs)
    (loc : gpr t 7 = gpr s 7) (ptr : gpr t 6 = slot s k) (len : dword t 2 = word32 pat.length)
    (bytes : Resident t.external (slot s k) pat) (small : k + pat.length ≤ 8) :
    Outcome s stop i raw (eat xs pat) := by
  have pos := h.pos k (by omega)
  obtain ⟨a,ha,val,_⟩ := h.compare (Nat.lt_of_lt_of_le (by decide) h.wide) (at3008 h.toSite) loc
    (pat := pat) (by rw [ptr]; exact ⟨.inl (h.writable k _ small),bytes⟩)
    (by rw [ptr]; unfold Below; intros; omega) (by omega) len
  obtain ⟨b,pb,gb,fb⟩ := at300d ha.toSite.start
  obtain ⟨u,pu,gu⟩ := at300f pb
  rw [fb,dword,val] at pu
  have next := ha.same pu (gu.trans gb)
  cases eq : eat xs pat <;> rw [eq] at next
  · exact fail next.toActive
  · exact ⟨u,next⟩

theorem controlByte (h : Run s t 0x2fae stop i raw xs) (ch : UInt8)
    (val : gpr t 0 = ch.toBitVec.setWidth 64) (small : ch.toNat < 32) :
    Outcome s stop i raw (eat xs (escapeByte ch)) := by
  obtain ⟨a,ha,bytes⟩ := spell h ch val
  obtain ⟨b,pb,gb⟩ := at2fcb ha.toSite.start
  have hb := ha.write pb gb
  obtain ⟨c,pc,gc⟩ := at2fce hb.toSite.start
  have hc := hb.write pc gc
  obtain ⟨d,pd,gd⟩ := at2fd2 hc.toSite.start
  have hd := hc.write pd gd
  obtain ⟨u,pu,gu⟩ := at2fd7 hd.toSite.start
  rw [escapeByte,ite_eq_left small]
  apply compareLocal (k := 1) (hd.same pu gu)
  · rw [gu,gd,gc,gb]; exact ha.regs.cur
  · rw [gu,gd,gc]; exact frameOffset hb.regs 1
  · rw [dword,gu,gd]; rfl
  · rw [pu.mem,pd.mem,pc.mem,pb.mem]; exact bytes
  · simp

theorem single (h : Run s t 0x2ffc stop i raw xs)
    (byte : Resident t.external (slot s 7) [ch]) :
    Outcome s stop i raw (eat xs [ch]) := by
  obtain ⟨a,pa,ga⟩ := at2ffc h.toSite.start
  have ha := h.write pa ga
  obtain ⟨b,pb,gb⟩ := at2fff ha.toSite.start
  have hb := ha.write pb gb
  obtain ⟨c,pc,gc⟩ := at3003 hb.toSite.start
  apply compareLocal (k := 7) (hb.write pc gc)
  · rw [gc,gb,ga]; exact h.regs.cur
  · rw [gc,gb]; exact frameOffset ha.regs 7
  · rw [dword,gc]; rfl
  · rw [pc.mem,pb.mem,pa.mem]; exact byte
  · simp

theorem escaped (h : Run s t 0x2fe4 stop i raw xs)
    (byte : Resident t.external (slot s 7) [ch]) :
    Outcome s stop i raw (eat xs [92,ch]) := by
  obtain ⟨a,pa,ga⟩ := at2fe4 h.toSite.start
  have ha := h.write pa ga
  obtain ⟨b,pb,gb⟩ := at2fe7 ha.toSite.start
  have hb := ha.write pb gb
  obtain ⟨c,pc,gc⟩ := at2fee hb.toSite.start
  have hc := hb.write pc gc
  have ptr : gpr c 6 = pcAt 0x27210 := by rw [gc,gb]; rfl
  have room := hc.free
  unfold Space at room
  obtain ⟨d,hd,val,delta⟩ := hc.compare (Nat.lt_of_lt_of_le (by decide) h.wide) (at2ff3 hc.toSite)
    (by rw [gc,gb,ga]; exact h.regs.cur) (pat := [92])
    (by rw [ptr]; exact hc.constants.buffer stringImage.2.1)
    (by rw [ptr]; change ∀ k, 0x100027210 ≤ k → k < 0x100027210+1 → ¬Below c 64 k
        unfold Below; intros; omega)
    (by decide) (by rw [dword,gc]; rfl)
  obtain ⟨e,pe,ge,fe⟩ := at2ff8 hd.toSite.start
  obtain ⟨u,pu,gu⟩ := at2ffa pe
  rw [fe,dword,val] at pu
  have next := hd.same pu (gu.trans ge)
  change Outcome s stop i raw (eat xs ([92] ++ [ch]))
  rw [eatAppend xs [92] [ch]]
  cases eq : eat xs [92] <;> rw [eq] at next
  · exact fail next.toActive
  · have pos := hc.pos 7 (by decide)
    have sp := hc.region
    have above := hc.above
    have src : Resident c.external (slot s 7) [ch] := by rw [pc.mem,pb.mem,pa.mem]; exact byte
    apply single next
    rw [pu.mem]
    exact delta.bytes src (by simp; omega) (by unfold Below Span; simp only [List.length_cons,List.length_nil]; intros; omega)

theorem printable (h : Run s t 0x2fd9 stop i raw xs) (ch : UInt8)
    (val : gpr t 0 = ch.toBitVec.setWidth 64) (small : ¬ch.toNat < 32)
    (byte : Resident t.external (slot s 7) [ch]) :
    Outcome s stop i raw (eat xs (escapeByte ch)) := by
  obtain ⟨a,pa,ga,fa⟩ := at2fd9 h.toSite.start
  obtain ⟨b,pb,gb⟩ := at2fdd pa
  rw [fa,val,show (ch.toBitVec.setWidth 64 == 92) = decide (ch = 92) from
    (by decide +kernel : ∀ v : UInt8, (v.toBitVec.setWidth 64 == 92) = decide (v = 92)) ch] at pb
  rw [escapeByte,ite_eq_right small]
  by_cases slash : ch = 92
  · rw [decide_eq_true slash] at pb
    rw [ite_eq_left (.inr slash)]
    exact escaped (h.same pb (gb.trans ga)) (pb.mem.symm ▸ byte)
  rw [decide_eq_false slash] at pb
  obtain ⟨c,pc,gc,fc⟩ := at2fdf pb
  obtain ⟨u,pu,gu⟩ := at2fe2 pc
  rw [fc,dword,gb,ga,val,show ((ch.toBitVec.setWidth 64).setWidth 32 == 34) = decide (ch = 34) from
    (by decide +kernel : ∀ v : UInt8, ((v.toBitVec.setWidth 64).setWidth 32 == 34) = decide (v = 34)) ch] at pu
  have next := h.same pu (gu.trans (gc.trans (gb.trans ga)))
  by_cases quote : ch = 34
  · rw [decide_eq_true quote] at next
    rw [ite_eq_left (.inl quote)]
    exact escaped next (pu.mem.symm ▸ byte)
  · rw [decide_eq_false quote] at next
    rw [ite_eq_right (not_or.mpr ⟨quote,slash⟩)]
    exact single next (pu.mem.symm ▸ byte)

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote
