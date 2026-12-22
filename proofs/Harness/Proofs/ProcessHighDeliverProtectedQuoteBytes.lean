import Harness.Proofs.ProcessHighDeliverProtectedQuoteState

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote.Protected
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
open ServiceElf.Transport (SafeReturn)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {stop pc : Nat} {p : Word} {pat raw : Bytes} {r : Option Bytes} {ch : UInt8}

open _root_.JobChannel.Harness

variable [Separate σ]

theorem certSpell (h : ProtectedRun s t 0x2fae stop i raw xs)
    (ch : UInt8) (value : gpr t 0 = ch.toBitVec.setWidth 64) :
    ∃ u, ProtectedRun s u 0x2fcb stop i raw xs ∧ Resident u.external (slot s 1)
      [92,117,48,48,digit (ch.toNat / 16),digit (ch.toNat % 16)] := by
  have p1 : gpr t 5 + 0xffffffffffffffd1 = slot s 1 := frameOffset h.regs 1
  obtain ⟨a,wa⟩ := step2fae h.toSite (by rw [p1]; exact h.saved.live.write (h.writable 1 4 (by decide)))
  obtain ⟨ha,_⟩ := h.put wa p1 (by decide)
  have bytes : Resident a.external (slot s 1) [92,117,48,48] := by
    rw [← p1]
    exact wa.toPutBlock.bytes (by decide) rfl (by
      intro j lt
      exact (by decide +kernel : ∀ k : Fin 4,
        storedByte (0x3030755c#32) k.val = ([92,117,48,48] : Bytes)[k.val]) ⟨j,lt⟩)
  obtain ⟨b,pb,gb⟩ := step2fb5 (PrivateCursor.start ha.toSite)
  obtain ⟨c,pc,gc⟩ := step2fb7 pb
  have rc := ha.toProtectedActive.move pc (by rw [gc,gb]; rfl)
  have cc : ProtectedRun s c 0x2fba stop i raw xs := by
    refine ⟨rc,ha.regs.keep ?_,ha.src,pc.mem.symm ▸ ha.rem⟩
    intro j mem
    have ne := (show ∀ r ∈ preserved, r ≠ 1 by decide) j mem
    rw [gc,gb]; simp only [setReg,ite_eq_right ne]
  have idx : gpr c 1 = word (ch.toNat/16) := by
    rw [gc,dword,gb,dword,wa.regs,value]
    exact high ch
  obtain ⟨read,eq⟩ := digitRead cc.forget idx (by have := ch.toNat_lt; omega)
  obtain ⟨d,pd,gd⟩ := step2fba (PrivateCursor.start cc.toSite) read
  have hd := cc.write pd gd
  have p5 : gpr d 5 + 0xffffffffffffffd5 = slot s 5 := frameOffset hd.regs 5
  obtain ⟨e,we⟩ := step2fbe hd.toSite (by rw [p5]; exact hd.saved.live.write (hd.writable 5 1 (by decide)))
  obtain ⟨he,de⟩ := hd.put we p5 (by decide)
  have left : Resident e.external (slot s 5) [digit (ch.toNat / 16)] := by
    rw [← p5]
    apply oneByte we.toPutBlock
    rw [octet,gd,eq]; exact narrow _ _
  have old : Resident e.external (slot s 1) [92,117,48,48] := by
    have pos := h.pos 1 (by decide)
    have right := h.pos 5 (by decide)
    have hi := h.free.2
    exact de.bytes ((pc.toCursor.join pd.toCursor).mem.symm ▸ bytes) (by simp; omega)
      (by unfold Span; simp; intros; omega)
  have five : Resident e.external (slot s 1) ([92,117,48,48] ++ [digit (ch.toNat / 16)]) := by
    apply old.append
    rw [slot,← bump_add]; exact left
  have same : gpr e 0 = ch.toBitVec.setWidth 64 := by rw [we.regs,gd,gc,gb,wa.regs]; exact value
  obtain ⟨f,pf,gf⟩ := step2fc1 (PrivateCursor.start he.toSite)
  have hf := he.write pf gf
  have idx' : gpr f 0 = word (ch.toNat%16) := by rw [gf,dword,same]; exact low ch
  obtain ⟨read',eq'⟩ := digitRead hf.forget idx' (by omega)
  obtain ⟨g,pg,gg⟩ := step2fc4 (PrivateCursor.start hf.toSite) read'
  have hg := hf.write pg gg
  have p6 : gpr g 5 + 0xffffffffffffffd6 = slot s 6 := frameOffset hg.regs 6
  obtain ⟨u,wu⟩ := step2fc8 hg.toSite (by rw [p6]; exact hg.saved.live.write (hg.writable 6 1 (by decide)))
  obtain ⟨hu,du⟩ := hg.put wu p6 (by decide)
  have last : Resident u.external (slot s 6) [digit (ch.toNat % 16)] := by
    rw [← p6]
    apply oneByte wu.toPutBlock
    rw [octet,gg,eq']; exact narrow _ _
  have saved := du.bytes ((pf.toCursor.join pg.toCursor).mem.symm ▸ five)
    (by have := h.pos 1 (by decide); have := h.free.2; simp; omega)
    (by have := h.pos 1 (by decide); have := h.pos 6 (by decide); unfold Span; simp; intros; omega)
  refine ⟨u,hu,saved.append (b := [digit (ch.toNat % 16)]) ?_⟩
  rw [slot,← bump_add]; exact last

def ProtectedOutcome (s : X86.State σ) (stop i : Nat) (raw : Bytes) : Option Bytes → Prop
  | none => BothResult s stop none
  | some ys => ∃ t, ProtectedRun s t 0x3011 stop i raw ys

variable [StackModel σ]

theorem certCompareLocal (test : ProtectedEatContract σ) (h : ProtectedRun s t 0x3008 stop i raw xs)
    (loc : gpr t 7 = gpr s 7) (ptr : gpr t 6 = slot s k) (len : dword t 2 = word32 pat.length)
    (bytes : Resident t.external (slot s k) pat) (small : k + pat.length ≤ 8) :
    ProtectedOutcome s stop i raw (eat xs pat) := by
  have pos := h.pos k (by omega)
  obtain ⟨a,ha,val,_⟩ := h.compare test (Nat.lt_of_lt_of_le (by decide) h.wide) (step3008 h.toSite) loc
    (pat := pat) (by rw [ptr]; exact ⟨.inl (h.writable k _ small),bytes⟩)
    (by rw [ptr]; unfold Below; intros; omega) (by omega) len
  obtain ⟨b,pb,gb,fb⟩ := step300d (PrivateCursor.start ha.toSite)
  obtain ⟨u,pu,gu⟩ := step300f pb
  rw [fb,dword,val] at pu
  have next := ha.same pu (gu.trans gb)
  cases eq : eat xs pat <;> rw [eq] at next
  · exact certFail next.toProtectedActive
  · exact ⟨u,next⟩

theorem certControlByte (test : ProtectedEatContract σ) (h : ProtectedRun s t 0x2fae stop i raw xs) (ch : UInt8)
    (val : gpr t 0 = ch.toBitVec.setWidth 64) (small : ch.toNat < 32) :
    ProtectedOutcome s stop i raw (eat xs (escapeByte ch)) := by
  obtain ⟨a,ha,bytes⟩ := certSpell h ch val
  obtain ⟨b,pb,gb⟩ := step2fcb (PrivateCursor.start ha.toSite)
  have hb := ha.write pb gb
  obtain ⟨c,pc,gc⟩ := step2fce (PrivateCursor.start hb.toSite)
  have hc := hb.write pc gc
  obtain ⟨d,pd,gd⟩ := step2fd2 (PrivateCursor.start hc.toSite)
  have hd := hc.write pd gd
  obtain ⟨u,pu,gu⟩ := step2fd7 (PrivateCursor.start hd.toSite)
  rw [escapeByte,ite_eq_left small]
  apply certCompareLocal test (k := 1) (hd.same pu gu)
  · rw [gu,gd,gc,gb]; exact ha.regs.cur
  · rw [gu,gd,gc]; exact frameOffset hb.regs 1
  · rw [dword,gu,gd]; rfl
  · rw [pu.mem,pd.mem,pc.mem,pb.mem]; exact bytes
  · simp

theorem certSingle (test : ProtectedEatContract σ) (h : ProtectedRun s t 0x2ffc stop i raw xs)
    (byte : Resident t.external (slot s 7) [ch]) :
    ProtectedOutcome s stop i raw (eat xs [ch]) := by
  obtain ⟨a,pa,ga⟩ := step2ffc (PrivateCursor.start h.toSite)
  have ha := h.write pa ga
  obtain ⟨b,pb,gb⟩ := step2fff (PrivateCursor.start ha.toSite)
  have hb := ha.write pb gb
  obtain ⟨c,pc,gc⟩ := step3003 (PrivateCursor.start hb.toSite)
  apply certCompareLocal test (k := 7) (hb.write pc gc)
  · rw [gc,gb,ga]; exact h.regs.cur
  · rw [gc,gb]; exact frameOffset ha.regs 7
  · rw [dword,gc]; rfl
  · rw [pc.mem,pb.mem,pa.mem]; exact byte
  · simp

theorem certEscaped (test : ProtectedEatContract σ) (h : ProtectedRun s t 0x2fe4 stop i raw xs)
    (byte : Resident t.external (slot s 7) [ch]) :
    ProtectedOutcome s stop i raw (eat xs [92,ch]) := by
  obtain ⟨a,pa,ga⟩ := step2fe4 (PrivateCursor.start h.toSite)
  have ha := h.write pa ga
  obtain ⟨b,pb,gb⟩ := step2fe7 (PrivateCursor.start ha.toSite)
  have hb := ha.write pb gb
  obtain ⟨c,pc,gc⟩ := step2fee (PrivateCursor.start hb.toSite)
  have hc := hb.write pc gc
  have ptr : gpr c 6 = pcAt 0x27210 := by rw [gc,gb]; rfl
  have room := hc.free
  unfold Space at room
  obtain ⟨d,hd,val,delta⟩ := hc.compare test (Nat.lt_of_lt_of_le (by decide) h.wide) (step2ff3 hc.toSite)
    (by rw [gc,gb,ga]; exact h.regs.cur) (pat := [92])
    (by rw [ptr]; exact hc.constants.buffer stringImage.2.1)
    (by rw [ptr]; change ∀ k, 0x100027210 ≤ k → k < 0x100027210+1 → ¬Below c 64 k
        unfold Below; intros; omega)
    (by decide) (by rw [dword,gc]; rfl)
  obtain ⟨e,pe,ge,fe⟩ := step2ff8 (PrivateCursor.start hd.toSite)
  obtain ⟨u,pu,gu⟩ := step2ffa pe
  rw [fe,dword,val] at pu
  have next := hd.same pu (gu.trans ge)
  change ProtectedOutcome s stop i raw (eat xs ([92] ++ [ch]))
  rw [eatAppend xs [92] [ch]]
  cases eq : eat xs [92] <;> rw [eq] at next
  · exact certFail next.toProtectedActive
  · have pos := hc.pos 7 (by decide)
    have sp := hc.region
    have above := hc.above
    have src : Resident c.external (slot s 7) [ch] := by rw [pc.mem,pb.mem,pa.mem]; exact byte
    apply certSingle test next
    rw [pu.mem]
    exact delta.bytes src (by simp; omega) (by unfold Below Span; simp only [List.length_cons,List.length_nil]; intros; omega)

theorem certPrintable (test : ProtectedEatContract σ) (h : ProtectedRun s t 0x2fd9 stop i raw xs) (ch : UInt8)
    (val : gpr t 0 = ch.toBitVec.setWidth 64) (small : ¬ch.toNat < 32)
    (byte : Resident t.external (slot s 7) [ch]) :
    ProtectedOutcome s stop i raw (eat xs (escapeByte ch)) := by
  obtain ⟨a,pa,ga,fa⟩ := step2fd9 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2fdd pa
  rw [fa,val,show (ch.toBitVec.setWidth 64 == 92) = decide (ch = 92) from
    (by decide +kernel : ∀ v : UInt8, (v.toBitVec.setWidth 64 == 92) = decide (v = 92)) ch] at pb
  rw [escapeByte,ite_eq_right small]
  by_cases slash : ch = 92
  · rw [decide_eq_true slash] at pb
    rw [ite_eq_left (.inr slash)]
    exact certEscaped test (h.same pb (gb.trans ga)) (pb.mem.symm ▸ byte)
  rw [decide_eq_false slash] at pb
  obtain ⟨c,pc,gc,fc⟩ := step2fdf pb
  obtain ⟨u,pu,gu⟩ := step2fe2 pc
  rw [fc,dword,gb,ga,val,show ((ch.toBitVec.setWidth 64).setWidth 32 == 34) = decide (ch = 34) from
    (by decide +kernel : ∀ v : UInt8, ((v.toBitVec.setWidth 64).setWidth 32 == 34) = decide (v = 34)) ch] at pu
  have next := h.same pu (gu.trans (gc.trans (gb.trans ga)))
  by_cases quote : ch = 34
  · rw [decide_eq_true quote] at next
    rw [ite_eq_left (.inl quote)]
    exact certEscaped test next (pu.mem.symm ▸ byte)
  · rw [decide_eq_false quote] at next
    rw [ite_eq_right (not_or.mpr ⟨quote,slash⟩)]
    exact certSingle test next (pu.mem.symm ▸ byte)

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote.Protected
