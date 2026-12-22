import Harness.Proofs.HighNumberPower

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Numeric
open _root_.JobChannel.Harness
open Transport (CertCursor CertWalk SafeReturn)
open Number (Live rest widths countEq plusZero Finish power decimal PlainInfo dotTest)
variable {xs ys zs ds : Bytes} {n k : Nat} {neg nz frac : Bool} {c : UInt8}
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsArgs (slotSP)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v w : X86.State σ} {i j pc next a stop : Nat} {b : UInt8} {z : Word}
variable [Separate σ] [StackModel σ]

theorem shortcut (p : Point s t u i 0x35de j []) (live : Live t u) :
    Complete s t i (j+0) (some (6,[])) := by
  have addr : gpr u 10 + (gpr u 15 <<< (2 : Nat)) + 0 = cell i 0 := by
    rw [live.1,p.base,p.kept 15 (by simp),p.index]; rfl
  obtain ⟨v,put⟩ := x35de (p.site decimalFound)
    (by rw [addr]; exact p.loaded.write (cell_area p.rowMax (by decide)))
  rw [addr] at put
  have row := cell_nat (k := 0) p.rowMax (by decide)
  have := p.rowPos
  have := p.rowMax
  obtain ⟨pv,ch,field⟩ := p.reply.fieldStore put (by omega)
  obtain ⟨a,ha,ga⟩ := x35e6 (CertCursor.start (pv.site decimalFound))
  have pa := pv.later ha (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨b,hb,gb⟩ := x35e9 (CertCursor.start (pa.site decimalFound)) (pa.read 72 8 (by decide) (by decide))
  obtain ⟨c,hc,gc⟩ := x35ed hb
  have pc := pa.later hc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
  have keep : ∀ r, r = 1 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 13 ∨ r = 14 ∨ r = 15 →
      gpr c r = gpr t r := by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gc,gb,ga,put.regs] <;>
      first | exact live.1 | exact live.2 | exact p.kept _ (by simp)
  have ax : gpr c 0 = gpr u 9 := by rw [gc,gb,ga,put.regs]; rfl
  change ∃ z, Finish s t z i j 6 ∧ CertWalk s z
  refine ⟨c,⟨?_,?_,ax.trans p.last,keep,.inr ⟨pc.toInReply,ax.trans (p.kept 9 (by simp)),?_,?_⟩⟩,pc.cert⟩
  · rw [hc.mem,ha.mem]
    exact p.deltaNum.trans (ch.widen (fun _ h => .inr (.inr h)))
  · have := p.args.depth
    have := p.args.localNat 88 (by decide)
    rw [hc.mem,ha.mem,ch.load _ _ (by omega) (by unfold SpanAt; intros; omega),p.ptr]
  · rw [hc.mem,ha.mem]
    exact field
  · rw [gc,gb,setReg,ite_eq_left rfl,pa.bp,hc.mem]; rfl

theorem afterFrac (exit : HighEpilogue) (p : Point s t u i 0x3543 j xs) (live : Live t u)
    (ptr : gpr u 0 = rawAt j) (mark : octet u 12 = 46) :
    Complete s t i (j+xs.length) (power neg nz n true xs) := by
  obtain ⟨a,ha,ga,fa⟩ := x3543 (CertCursor.start (p.site decimalFound))
  obtain ⟨b,hb,gb⟩ := x3546 ha
  rw [fa,ptr] at hb
  cases xs with
  | nil =>
    rw [p.last,List.length_nil,Nat.add_zero,beq_self_eq_true] at hb
    have pb := p.step hb (by intro r _; rw [gb,ga])
    exact shortcut pb (by unfold Live; rw [gb,ga]; exact live)
  | cons x xs =>
    rw [beq_eq_false_iff_ne.mpr p.ne] at hb
    obtain ⟨c,hc,gc⟩ := x354c hb (by
      rw [gb,ga,ptr,plusZero]; exact p.byte.1.of_external_eq hb.mem)
    obtain ⟨d,hd,gd⟩ := x354f hc
    have pd := p.step hd (by
      rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gd,gc,gb,ga] <;> rfl)
    apply runPower exit pd (by unfold Live; rw [gd,gc,gb,ga]; exact live) (by rw [gd,gc,gb,ga]; exact ptr)
    · rw [octet,gd,gc,setReg,ite_eq_left rfl,setWidth_mergeGPR8,hb.mem,gb,ga,ptr,plusZero,p.byte.2]
    · have m : octet d 12 = 46 := by rw [octet,gd,gc,gb,ga]; exact mark
      rw [m]; rfl
    · intro impossible; contradiction

theorem fractionCheck (exit : HighEpilogue) (p : Point s t u i 0x353b (j + Number.width xs) (rest xs))
    (live : Live t u) (ptr : gpr u 0 = rawAt (j + Number.width xs))
    (start : gpr u 7 = rawAt j) (mark : octet u 12 = 46) :
    Complete s t i (j+xs.length)
      (if Number.width xs = 0 then none else power neg nz n true (rest xs)) := by
  obtain ⟨a,ha,ga,fa⟩ := x353b (CertCursor.start (p.site decimalFound))
  obtain ⟨b,hb,gb⟩ := x353d ha
  rw [fa,dword,dword,ptr,start,countEq (by have := p.fit; omega)] at hb
  have pb := p.step hb (by intro r _; rw [gb,ga])
  split
  · rename_i zero
    rw [decide_eq_true zero] at pb
    exact pb.reply.reject exit
  · rename_i nonzero
    rw [decide_eq_false nonzero] at pb
    rw [← widths xs,← Nat.add_assoc]
    exact afterFrac exit pb (by unfold Live; rw [gb,ga]; exact live) (by rw [gb,ga]; exact ptr) (by rw [octet,gb,ga]; exact mark)

theorem runFracDigits (exit : HighEpilogue) (p : Point s t u i 0x350e j (b::xs))
    (live : Live t u) (ptr : gpr u 7 = rawAt j) (mark : octet u 12 = 46) :
    Complete s t i (j+(b::xs).length)
      (if Number.width (b::xs) = 0 then none else power neg nz n true (rest (b::xs))) := by
  obtain ⟨v,put⟩ := x350e (p.site decimalFound) (p.room 56 (.inr rfl))
  obtain ⟨pv,saved⟩ := p.spill put
  obtain ⟨a,ha,ga⟩ := x3512 (CertCursor.start (pv.site decimalFound))
  obtain ⟨c,hc,gc⟩ := x3515 ha
  have pc := pv.step hc (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gc,ga] <;> rfl)
  obtain ⟨d,pd,endPtr,keep,ch⟩ := fractionBlock.digits pc
    (by rw [gc,ga,put.regs]; exact ptr)
  rw [hc.mem] at ch
  have old : memLoad d.external (frameAt s 56) 64 = gpr u 13 := by
    have := p.args.localNat 56 (by decide)
    have := p.args.localNat 88 (by decide)
    have := p.args.depth
    rw [ch.load _ _ (by omega) (by unfold SpanAt; intros; omega),saved]
  have table : gpr d 13 = gpr t 10 := by
    rw [keep _ (by decide) (by decide),gc,ga,put.regs]; exact live.1
  obtain ⟨e,he,ge⟩ := x3534 (CertCursor.start (pd.site decimalFound))
  have pe := pd.step he (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [ge] <;> rfl)
  obtain ⟨f,hf,gf⟩ := x3537 (CertCursor.start (pe.site decimalFound)) (pe.read 56 8 (by decide) (by decide))
  have ret : memLoad e.external (gpr e 5 + (-56#64)) 64 = gpr t 13 := by
    rw [he.mem,pe.bp]; exact old.trans live.2
  have pf := pe.step hf (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gf] <;> rfl)
  have lf : Live t f := by
    rw [Live,gf,ret,ge,table]
    exact ⟨rfl,rfl⟩
  apply fractionCheck exit pf lf (by rw [gf,ge]; exact endPtr)
  · have dx : gpr d 7 = rawAt j := by
      rw [keep _ (by decide) (by decide),gc,ga,put.regs]; exact ptr
    rw [gf,ge]; exact dx
  · have mx : octet d 12 = 46 := by
      rw [octet,keep _ (by decide) (by decide),gc,ga,put.regs]; exact mark
    rw [octet,gf,ge]; exact mx

theorem runFraction (exit : HighEpilogue) (p : Point s t u i 0x34ff j (b::xs)) (live : Live t u)
    (ptr : gpr u 7 = rawAt j) (mark : octet u 12 = 46) :
    Complete s t i (j+(b::xs).length)
      (if Number.width xs = 0 then none else power neg nz n true (rest xs)) := by
  obtain ⟨a,ha,ga⟩ := x34ff (CertCursor.start (p.site decimalFound))
  have pa := p.step ha (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [ga] <;> rfl)
  obtain ⟨v,put⟩ := x3502 (pa.site decimalFound) (pa.room 88 (.inl rfl))
  have plus : gpr a 7 = rawAt (j+1) := by rw [ga,setReg,ite_eq_left rfl,rawAt_next,ptr]
  obtain ⟨pv,_⟩ := pa.advance put plus
  have new : gpr v 7 = rawAt (j+1) := by rw [put.regs,plus]
  obtain ⟨c,hc,gc⟩ := x3506 (CertCursor.start (pv.site decimalFound))
  obtain ⟨d,hd,gd,fd⟩ := x3509 hc
  obtain ⟨e,he,ge⟩ := x350c hd
  have pe := pv.step he (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [ge,gd,gc] <;> rfl)
  have le : Live t e := by unfold Live; rw [ge,gd,gc,put.regs,ga]; exact live
  have pos : gpr e 7 = rawAt (j+1) := by rw [ge,gd,gc]; exact new
  have dot : octet e 12 = 46 := by rw [octet,ge,gd,gc,put.regs,ga]; exact mark
  have condD : cond d 3 = !decide ((rawAt (j+1)).toNat < (gpr v 9).toNat) := by
    rw [fd,gc,setReg,ite_eq_right (by decide),setReg,ite_eq_right (by decide),new]
  rw [condD] at pe
  rw [List.length_cons,show j+(xs.length+1) = j+1+xs.length by omega]
  cases xs with
  | nil =>
    rw [pv.last,List.length_nil,Nat.add_zero,decide_eq_false (Nat.lt_irrefl _)] at pe
    exact fractionCheck exit (j := j+1) (xs := []) pe le (by rw [ge,gd,gc]; exact new) pos dot
  | cons x xs =>
    rw [decide_eq_true pv.lt] at pe
    exact runFracDigits exit pe le pos dot

theorem noFraction (exit : HighEpilogue) (p : Point s t u i 0x3551 j (b::xs)) (live : Live t u)
    (ptr : gpr u 7 = rawAt j) (byte : octet u 12 = b.toBitVec) (diff : b ≠ 46)
    (info : PlainInfo u neg nz n) :
    Complete s t i (j+(b::xs).length) (power neg nz n false (b::xs)) := by
  obtain ⟨a,ha,ga⟩ := x3551 (CertCursor.start (p.site decimalFound))
  obtain ⟨c,hc,gc⟩ := x3554 ha
  have pc := p.step hc (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gc,ga] <;> rfl)
  apply runPower exit pc (by unfold Live; rw [gc,ga]; exact live) (by rw [gc,ga]; exact ptr)
  · rw [octet,gc,setReg,ite_eq_left rfl,dword,ga,
      BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_setWidth_of_le _ (by decide)]
    exact byte
  · have same : octet c 12 = b.toBitVec := by rw [octet,gc,ga]; exact byte
    rw [same,dotTest,decide_eq_false diff]
  · intro _
    exact ⟨by rw [dword,gc,ga]; exact info.count,by rw [octet,gc,ga]; exact info.minus,
      by rw [octet,gc,ga]; exact info.nonzero⟩

theorem runDecimal (exit : HighEpilogue) (p : Point s t u i 0x34ea j xs) (live : Live t u)
    (ptr : gpr u 7 = rawAt j) (info : PlainInfo u neg nz n) :
    Complete s t i (j+xs.length) (decimal neg nz n xs) := by
  obtain ⟨a,ha,ga⟩ := x34ea (CertCursor.start (p.site decimalFound))
  obtain ⟨b,hb,gb,fb⟩ := x34ed ha
  obtain ⟨c,hc,gc⟩ := x34f0 hb
  have pc := p.step hc (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gc,gb,ga] <;> rfl)
  have lc : Live t c := (by unfold Live; rw [gc,gb,ga]; exact live)
  have args : PlainInfo c neg nz n :=
    ⟨by rw [dword,gc,gb,ga]; exact info.count,by rw [octet,gc,gb,ga]; exact info.minus,
      by rw [octet,gc,gb,ga]; exact info.nonzero⟩
  have atEnd : cond b 4 = (rawAt j == gpr u 9) := by
    rw [fb,ga,setReg,ite_eq_right (by decide),setReg,ite_eq_right (by decide),ptr]
  rw [atEnd] at pc
  cases xs with
  | nil =>
    rw [p.last,List.length_nil,Nat.add_zero,beq_self_eq_true] at pc
    exact runPlain exit pc lc (by rw [gc,gb,ga]; exact p.last) args
  | cons x xs =>
    rw [beq_eq_false_iff_ne.mpr p.ne] at pc
    have pos : gpr c 7 = rawAt j := by rw [gc,gb,ga]; exact ptr
    obtain ⟨d,hd,gd⟩ := x34f6 (CertCursor.start (pc.site decimalFound))
      (by rw [pos,plusZero]; exact pc.byte.1)
    rw [pos,plusZero,pc.byte.2] at gd
    obtain ⟨e,he,ge,fe⟩ := x34f9 hd
    obtain ⟨f,hf,gf⟩ := x34fd he
    rw [fe,octet,gd,setReg,ite_eq_left rfl,setWidth_mergeGPR8,dotTest] at hf
    have pf := pc.step hf (by
      rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gf,ge,gd] <;> rfl)
    have lf : Live t f := (by unfold Live; rw [gf,ge,gd]; exact lc)
    have dot : octet f 12 = x.toBitVec := by
      rw [octet,gf,ge,gd,setReg,ite_eq_left rfl,setWidth_mergeGPR8]
    have loc : gpr f 7 = rawAt j := by rw [gf,ge,gd]; exact pos
    simp only [decimal,List.head?_cons,Option.some.injEq,List.tail_cons]
    split
    · rename_i yes
      rw [decide_eq_true yes] at pf
      exact runFraction exit pf lf loc (by rw [dot,yes]; rfl)
    · rename_i no
      rw [decide_eq_false no] at pf
      exact noFraction exit pf lf loc dot no
        ⟨by rw [dword,gf,ge,gd]; exact args.count,by rw [octet,gf,ge,gd]; exact args.minus,
          by rw [octet,gf,ge,gd]; exact args.nonzero⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Numeric
