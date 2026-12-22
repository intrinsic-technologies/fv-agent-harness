import Harness.Proofs.HighNumberFraction
import Harness.Proofs.HighNumberSpec
import Harness.Proofs.HighAtomSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Numeric
open _root_.JobChannel.Harness
open Transport (CertCursor CertWalk SafeReturn)
open Number (Live rest widths countSub plusZero whole zeroTest decimal flag)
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

theorem runZero (exit : HighEpilogue) (p : Point s t u i 0x349e j (b::xs)) (live : Live t u)
    (ptr : gpr u 0 = rawAt j) (minus : octet u 2 = flag neg) :
    Complete s t i (j+(b::xs).length) (decimal neg false 1 xs) := by
  obtain ⟨a,ha,ga⟩ := x349e (CertCursor.start (p.site decimalFound))
  have pa := p.step ha (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [ga] <;> rfl)
  have loc : gpr a 0 = rawAt (j+1) := by rw [ga,setReg,ite_eq_left rfl,rawAt_next,ptr]
  obtain ⟨v,put⟩ := x34a1 (pa.site decimalFound) (pa.room 88 (.inl rfl))
  obtain ⟨pv,_⟩ := pa.advance put loc
  obtain ⟨c,hc,gc⟩ := x34a5 (CertCursor.start (pv.site decimalFound))
  obtain ⟨d,hd,gd⟩ := x34aa hc
  obtain ⟨e,he,ge⟩ := x34ad hd
  obtain ⟨f,hf,gf⟩ := x34b0 he
  rw [BitVec.xor_self] at gd
  have pf := pv.step hf (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gf,ge,gd,gc] <;> rfl)
  rw [List.length_cons,show j+(xs.length+1) = j+1+xs.length by omega]
  apply runDecimal exit pf (by unfold Live; rw [gf,ge,gd,gc,put.regs,ga]; exact live)
    (by rw [gf,ge,gd,gc,put.regs]; exact loc)
  exact ⟨by rw [dword,gf,ge,gd,gc]; rfl,by rw [octet,gf,ge,gd,gc,put.regs,ga]; exact minus,
    by rw [octet,gf,ge,gd]; rfl⟩

theorem wholeCheck (exit : HighEpilogue) (p : Point s t u i 0x34df (j + Number.width xs) (rest xs)) (live : Live t u)
    (minus : octet u 2 = flag neg) (start : gpr u 0 = rawAt j)
    (ptr : gpr u 7 = rawAt (j + Number.width xs)) (stop : gpr u 6 = rawAt (j + Number.width xs)) :
    Complete s t i (j+xs.length)
      (if Number.width xs = 0 then none else decimal neg true (Number.width xs) (rest xs)) := by
  obtain ⟨a,ha,ga⟩ := x34df (CertCursor.start (p.site decimalFound))
  obtain ⟨b,hb,gb,fb⟩ := x34e2 ha
  obtain ⟨c,hc,gc⟩ := x34e4 hb
  have fit : j + Number.width xs ≤ 4194304 := by have := p.fit; omega
  have diff : dword a 6 - dword a 0 = BitVec.ofNat 32 (Number.width xs) := by
    rw [dword,dword,ga]
    change (gpr u 6).setWidth 32 - (gpr u 0).setWidth 32 = _
    rw [stop,start,countSub fit]
  have len : (BitVec.ofNat 32 (Number.width xs)).toNat = Number.width xs := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [fb,diff] at hc
  rw [diff] at gb
  have pc := p.step hc (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gc,gb,ga] <;> rfl)
  split
  · rename_i zero
    rw [zero] at pc
    exact pc.reply.reject exit
  · rename_i pos
    have ne : BitVec.ofNat 32 (Number.width xs) ≠ 0 := by
      intro e
      rw [e] at len
      exact pos len.symm
    rw [beq_eq_false_iff_ne.mpr ne] at pc
    rw [← widths xs,← Nat.add_assoc]
    apply runDecimal exit pc (by unfold Live; rw [gc,gb,ga]; exact live) (by rw [gc,gb,ga]; exact ptr)
    constructor
    · rw [dword,gc,gb,setReg,ite_eq_left rfl,
        BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq,len]
    · rw [octet,gc,gb,ga]; exact minus
    · rw [octet,gc,gb,setReg,ite_eq_right (by decide),ga,setReg,ite_eq_left rfl,setWidth_mergeGPR8]
      rfl

theorem runWholeDigits (exit : HighEpilogue) (p : Point s t u i 0x34b2 j xs) (live : Live t u)
    (ptr : gpr u 0 = rawAt j) (minus : octet u 2 = flag neg) :
    Complete s t i (j+xs.length)
      (if Number.width xs = 0 then none else decimal neg true (Number.width xs) (rest xs)) := by
  obtain ⟨a,ha,ga⟩ := x34b2 (CertCursor.start (p.site decimalFound))
  obtain ⟨b,hb,gb⟩ := x34b5 ha
  obtain ⟨c,hc,gc,fc⟩ := x34b8 hb
  obtain ⟨d,hd,gd⟩ := x34bb hc
  have flagC : cond c 3 = !decide ((rawAt j).toNat < (gpr u 9).toNat) := by
    rw [fc,gb,ga]
    change (!decide ((gpr u 0).toNat < (gpr u 9).toNat)) = _
    rw [ptr]
  rw [flagC] at hd
  cases xs with
  | nil =>
    rw [p.last,List.length_nil,Nat.add_zero,decide_eq_false (Nat.lt_irrefl _)] at hd
    have pd := p.step hd (by
      rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gd,gc,gb,ga] <;> rfl)
    exact wholeCheck exit (xs := []) (j := j) pd (by unfold Live; rw [gd,gc,gb,ga]; exact live)
      (by rw [octet,gd,gc,gb,ga]; exact minus)
      (by rw [gd,gc,gb,ga]; exact ptr) (by rw [gd,gc,gb,ga]; exact ptr)
      (by rw [gd,gc,gb,ga]; exact ptr)
  | cons x xs =>
    rw [decide_eq_true p.lt] at hd
    obtain ⟨e,he,ge⟩ := x34bd hd
    have pe := p.step he (by
      rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [ge,gd,gc,gb,ga] <;> rfl)
    obtain ⟨v,pv,endPtr,keep,_⟩ := wholeBlock.digits pe (by rw [ge,gd,gc,gb,ga]; exact ptr)
    obtain ⟨f,hf,gf⟩ := x34dc (CertCursor.start (pv.site decimalFound))
    have pf := pv.step hf (by
      rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gf] <;> rfl)
    have lv : Live t v := by
      unfold Live
      rw [keep _ (by decide) (by decide),keep 13 (by decide) (by decide),ge,gd,gc,gb,ga]
      exact live
    apply wholeCheck exit pf (by unfold Live; rw [gf]; exact lv) _ _ (by rw [gf]; exact endPtr)
      (by rw [gf]; exact endPtr)
    · rw [octet,gf,setReg,ite_eq_right (by decide),keep _ (by decide) (by decide),ge,gd,gc,gb,ga]
      exact minus
    · rw [gf,setReg,ite_eq_right (by decide),keep _ (by decide) (by decide),ge,gd,gc,gb,ga]
      exact ptr

theorem runWhole (exit : HighEpilogue) (p : Point s t u i 0x3494 j xs) (live : Live t u)
    (ptr : gpr u 0 = rawAt j) (minus : octet u 2 = flag neg) :
    Complete s t i (j+xs.length) (whole neg xs) := by
  obtain ⟨a,ha,ga,fa⟩ := x3494 (CertCursor.start (p.site decimalFound))
  obtain ⟨b,hb,gb⟩ := x3497 ha
  rw [fa,ptr] at hb
  cases xs with
  | nil =>
    rw [p.last,List.length_nil,Nat.add_zero,beq_self_eq_true] at hb
    have pb := p.step hb (by intro r _; rw [gb,ga])
    exact runWholeDigits exit pb (by unfold Live; rw [gb,ga]; exact live)
      (by rw [gb,ga]; exact ptr) (by rw [octet,gb,ga]; exact minus)
  | cons x xs =>
    rw [beq_eq_false_iff_ne.mpr p.ne] at hb
    obtain ⟨c,hc,gc,fc⟩ := x3499 hb
      (by rw [gb,ga,ptr,plusZero]; exact p.byte.1.of_external_eq hb.mem)
    obtain ⟨d,hd,gd⟩ := x349c hc
    rw [fc,hb.mem,gb,ga,ptr,plusZero,p.byte.2,zeroTest] at hd
    have pd := p.step hd (by intro r _; rw [gd,gc,gb,ga])
    have ld : Live t d := by unfold Live; rw [gd,gc,gb,ga]; exact live
    have ax : gpr d 0 = rawAt j := by rw [gd,gc,gb,ga,ptr]
    have dx : octet d 2 = flag neg := by rw [octet,gd,gc,gb,ga]; exact minus
    simp only [whole,List.head?_cons,Option.some.injEq,List.tail_cons]
    split
    · rename_i zero
      rw [decide_eq_true zero] at pd
      exact runZero exit pd ld ax dx
    · rename_i other
      rw [decide_eq_false other] at pd
      exact runWholeDigits exit pd ld ax dx

theorem runParse (exit : HighEpilogue) (p : Number.Start s t i j xs)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    Complete s t i (j+xs.length) (Number.parse xs) := by
  have q : Point s t t i (if xs.head? = some 45 then 0x348b else 0x3494) j xs :=
    ⟨p.begin,safe,walk⟩
  unfold Number.parse
  split
  · rename_i minus
    rw [ite_eq_left minus] at q
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨a,ha,ga⟩ := x348b (CertCursor.start (q.site decimalFound))
      have pa := q.step ha (by
        rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [ga] <;> rfl)
      have loc : gpr a 0 = rawAt (j+1) := by rw [ga,setReg,ite_eq_left rfl,rawAt_next,p.head]
      obtain ⟨v,put⟩ := x348e (pa.site decimalFound) (pa.room 88 (.inl rfl))
      obtain ⟨pv,_⟩ := pa.advance put loc
      obtain ⟨d,hd,gd⟩ := x3492 (CertCursor.start (pv.site decimalFound))
      have pd := pv.step hd (by
        rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gd] <;> rfl)
      rw [List.length_cons,show j+(xs.length+1) = j+1+xs.length by omega]
      exact runWhole exit pd (by rw [Live,gd,put.regs,ga]; exact ⟨rfl,rfl⟩)
        (by rw [gd,put.regs]; exact loc)
        (by rw [octet,gd,setReg,ite_eq_left rfl,setWidth_mergeGPR8]; rfl)
  · rename_i pos
    rw [ite_eq_right pos] at q
    exact runWhole exit q ⟨rfl,rfl⟩ p.head (by rw [octet,p.zero]; rfl)

def Result (s t : X86.State σ) (i j : Nat) : Option (Nat × Nat) → Prop
  | none => ∃ u, ReplyDone s u [] ∧ CertWalk s u
  | some (k,n) => ∃ u, Number.Finish s t u i (j+n) k ∧ CertWalk s u

theorem run (exit : HighEpilogue) (p : Number.Start s t i j xs)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    Result s t i j (Number.scan xs) := by
  have h := runParse exit p safe walk
  cases eq : Number.parse xs with
  | none =>
    rw [Number.scan,eq]
    rw [eq] at h
    exact h
  | some pair =>
    obtain ⟨kind,ys⟩ := pair
    have ok : Number.scan xs = some (kind,xs.length-ys.length) := by
      rw [Number.scan,eq]; rfl
    have pos := (Number.sound ok).2.1
    rw [ok,Result,show j + (xs.length-ys.length) = j + xs.length - ys.length by omega]
    rw [eq] at h
    exact h

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Numeric

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Tools (ws)
open Doc.Atom (Arrived numericCursor)

theorem highNumber (exit : HighEpilogue) (storeKind : HighStoreKind) (gate : HighGate) :
    HighNumber := by
  intro σ _ _ _ _ _ _ _ _ s t b xs n i j d ro p safe walk
  have start : Number.Start s t i j (b::xs) :=
    ⟨p.toInReply,p.saved.low,p.saved.high,p.cursor.fit,p.cursor.src,p.cursor.here,
      p.cursor.last,p.cursor.ptr,p.zero,p.regs.rows,p.index,p.regs.model⟩
  have run := Numeric.run exit start safe walk
  cases eq : Number.scan (b::xs) with
  | none => rw [eq] at run; exact run
  | some pair =>
    obtain ⟨kind,len⟩ := pair
    rw [eq,Numeric.Result] at run
    obtain ⟨u,r,walkU⟩ := run
    obtain ⟨tags,_,bound,_⟩ := Number.sound eq
    have scan := numericCursor p.toCore p.saved.high bound r
    have flags : Doc.Flags u n := p.regs.move (by
      rintro _ (rfl|rfl|rfl|rfl|rfl) <;> exact r.keep _ (by decide))
    have idx := (r.keep 15 (by decide)).trans p.index
    have lenRaw : j+len+((b::xs).drop len).length = n := by
      have := p.lenRaw
      rw [List.length_drop]; omega
    dsimp only
    rcases r.exit with ⟨here,reg⟩|⟨here,endAt,tag,depth⟩
    · have ready : Arrived s u n i (j+len) kind ((b::xs).drop len) :=
        ⟨⟨here,flags,scan,lenRaw⟩,idx,reg⟩
      obtain ⟨v,tagged,walkV⟩ := storeKind ro ready p.saved.low p.saved.high walkU
      obtain ⟨w,out,same,_,walkW⟩ := gate tagged (by omega) walkV
      rw [ite_eq_right (by omega)] at out
      refine ⟨w,out,by rw [same]; exact tagged.tag,?_,walkW⟩
      rw [same]
      exact r.delta.trans (tagged.diff.widen (fun _ h =>
        h.elim (fun x => .inr (.inr x)) (fun x => .inl x)))
    · have empty : (b::xs).drop len = [] := by
        cases e : (b::xs).drop len with
        | nil => rfl
        | cons y ys =>
          rw [e] at scan
          exact (scan.neq (endAt.trans (r.keep 9 (by decide)).symm)).elim
      rw [empty] at scan lenRaw
      have last : n-(ws []).length = j+len := by simpa [ws] using lenRaw.symm
      rw [empty,last]
      exact ⟨u,⟨⟨here,flags,scan,lenRaw⟩,idx,depth⟩,tag,r.delta,walkU⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
