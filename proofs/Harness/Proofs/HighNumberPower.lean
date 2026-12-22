import Harness.Proofs.HighNumberDigits

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Numeric
open _root_.JobChannel.Harness
open Transport (CertCursor CertWalk SafeReturn)
open Number (Live rest widths countEq plusZero expDigits expSign signTest
  testE power flag PlainInfo)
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

theorem finishExp (exit : HighEpilogue) (p : Point s t u i 0x35f2 (j + Number.width xs) (rest xs))
    (live : Live t u) (ptr : gpr u 2 = rawAt (j + Number.width xs)) (start : gpr u 6 = rawAt j) :
    Complete s t i (j+xs.length) (expDigits xs) := by
  obtain ⟨a,ha,ga⟩ := x35f2 (CertCursor.start (p.site decimalFound))
  obtain ⟨b,hb,gb⟩ := x35f7 ha
  obtain ⟨c,hc,gc,fc⟩ := x35fa hb
  obtain ⟨d,hd,gd⟩ := x35fc hc
  have count : cond c 4 = decide (Number.width xs = 0) := by
    rw [fc,dword,dword,gb,ga]
    change ((gpr u 2).setWidth 32 == (gpr u 6).setWidth 32) = _
    rw [ptr,start,countEq (by have := p.fit; omega)]
  rw [count] at hd
  have pd := p.step hd (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gd,gc,gb,ga] <;> rfl)
  unfold expDigits
  split
  · rename_i zero
    rw [decide_eq_true zero] at pd
    exact pd.reply.reject exit
  · rename_i ne
    rw [decide_eq_false ne] at pd
    rw [← widths xs,← Nat.add_assoc]
    exact pd.finish (by unfold Live; rw [gd,gc,gb,ga]; exact live)
      (by rw [gd,gc,gb,ga]; exact ptr) (by rw [dword,gd,gc,gb,ga]; rfl)

theorem runExpDigits (exit : HighEpilogue) (p : Point s t u i 0x3588 j xs)
    (live : Live t u) (ptr : gpr u 2 = rawAt j) :
    Complete s t i (j+xs.length) (expDigits xs) := by
  obtain ⟨a,ha,ga,fa⟩ := x3588 (CertCursor.start (p.site decimalFound))
  obtain ⟨b,hb,gb⟩ := x358b ha
  rw [fa,ptr] at hb
  cases xs with
  | nil =>
    rw [p.last,List.length_nil,Nat.add_zero,decide_eq_false (Nat.lt_irrefl _)] at hb
    obtain ⟨c,hc,gc⟩ := x35ef hb
    have pc := p.step hc (by
      rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gc,gb,ga] <;> rfl)
    exact finishExp exit (xs := []) (j := j) pc (by unfold Live; rw [gc,gb,ga]; exact live)
      (by rw [gc,gb,ga]; exact ptr) (by rw [gc,gb,ga]; exact ptr)
  | cons b' bs =>
    rw [decide_eq_true p.lt] at hb
    obtain ⟨c,hc,gc⟩ := x358d hb
    have pc := p.step hc (by
      rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gc,gb,ga] <;> rfl)
    obtain ⟨v,pv,endPtr,keep,_⟩ := exponentBlock.digits pc (by rw [gc,gb,ga]; exact ptr)
    obtain ⟨d,hd,gd⟩ := x35ac (CertCursor.start (pv.site decimalFound))
    obtain ⟨e,he,ge⟩ := x35af hd
    obtain ⟨f,hf,gf⟩ := x35b2 he
    have pf := pv.step hf (by
      rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gf,ge,gd] <;> rfl)
    have lv : Live t v := by
      unfold Live
      rw [keep _ (by decide) (by decide),keep 13 (by decide) (by decide),gc,gb,ga]
      exact live
    have old : gpr v 2 = rawAt j := by
      rw [keep _ (by decide) (by decide),gc,gb,ga]; exact ptr
    exact finishExp exit pf (by unfold Live; rw [gf,ge,gd]; exact lv) (by rw [gf,ge,gd]; exact endPtr)
      (by rw [gf,ge,gd]; exact old)

theorem shiftSign (exit : HighEpilogue) (p : Point s t u i 0x357d j (b::xs))
    (live : Live t u) (prev : gpr u 0 + 1 = rawAt j) :
    Complete s t i (j+(b::xs).length) (expDigits xs) := by
  obtain ⟨a,ha,ga⟩ := x357d (CertCursor.start (p.site decimalFound))
  have pa := p.step ha (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [ga] <;> rfl)
  have nextPtr : gpr a 0 = rawAt (j+1) := by
    rw [ga,setReg,ite_eq_left rfl,rawAt_next,← prev,BitVec.add_assoc]
    rfl
  obtain ⟨v,put⟩ := x3581 (pa.site decimalFound) (pa.room 88 (.inl rfl))
  obtain ⟨pv,_⟩ := pa.advance put nextPtr
  obtain ⟨d,hd,gd⟩ := x3585 (CertCursor.start (pv.site decimalFound))
  have pd := pv.step hd (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gd] <;> rfl)
  rw [List.length_cons,show j+(xs.length+1) = j+1+xs.length by omega]
  exact runExpDigits exit pd (by unfold Live; rw [gd,put.regs,ga]; exact live)
    (by rw [gd,setReg,ite_eq_left rfl,put.regs]; exact nextPtr)

theorem runSign (exit : HighEpilogue) (p : Point s t u i 0x356b j xs)
    (live : Live t u) (prev : gpr u 0 + 1 = rawAt j) (ptr : gpr u 2 = rawAt j) :
    Complete s t i (j+xs.length) (expSign xs) := by
  obtain ⟨a,ha,ga,fa⟩ := x356b (CertCursor.start (p.site decimalFound))
  obtain ⟨b,hb,gb⟩ := x356e ha
  rw [fa,ptr] at hb
  cases xs with
  | nil =>
    rw [p.last,List.length_nil,Nat.add_zero,beq_self_eq_true] at hb
    obtain ⟨c,hc,gc⟩ := x35d6 hb
    obtain ⟨d,hd,gd⟩ := x35d9 hc
    obtain ⟨e,he,ge⟩ := x35dc hd
    have pe := p.step he (by
      rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [ge,gd,gc,gb,ga] <;> rfl)
    have h9 : gpr u 9 = rawAt j := p.last
    exact finishExp exit (j := j) (xs := []) pe (by unfold Live; rw [ge,gd,gc,gb,ga]; exact live)
      (by rw [ge,gd,gc,gb,ga]; exact h9) (by rw [ge,gd,gc,gb,ga]; exact h9)
  | cons x xs =>
    rw [beq_eq_false_iff_ne.mpr p.ne] at hb
    obtain ⟨c,hc,gc⟩ := x3570 hb (by
      rw [gb,ga,ptr,plusZero]; exact p.byte.1.of_external_eq hb.mem)
    rw [hb.mem,gb,ga,ptr,plusZero,p.byte.2] at gc
    obtain ⟨d,hd,gd,fd⟩ := x3573 hc
    obtain ⟨e,he,ge⟩ := x3576 hd
    rw [fd,dword,gc,setReg,ite_eq_left rfl,(signTest x).1] at he
    simp only [expSign,List.head?_cons,Option.some.injEq,List.tail_cons]
    by_cases neg : x = 45
    · rw [decide_eq_true neg] at he
      rw [ite_eq_left (Or.inl neg)]
      have pe := p.step he (by
        rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [ge,gd,gc] <;> rfl)
      exact shiftSign exit pe (by unfold Live; rw [ge,gd,gc]; exact live) (by rw [ge,gd,gc]; exact prev)
    rw [decide_eq_false neg] at he
    obtain ⟨f,hf,gf,ff⟩ := x3578 he
    obtain ⟨g,hg,gg⟩ := x357b hf
    rw [ff,dword,ge,gd,gc,setReg,ite_eq_left rfl,(signTest x).2] at hg
    have pg := p.step hg (by
      rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gg,gf,ge,gd,gc] <;> rfl)
    have lg : Live t g := (by unfold Live; rw [gg,gf,ge,gd,gc]; exact live)
    by_cases plus : x = 43
    · rw [decide_eq_true plus] at pg
      rw [ite_eq_left (Or.inr plus)]
      exact shiftSign exit pg lg (by rw [gg,gf,ge,gd,gc]; exact prev)
    rw [decide_eq_false plus] at pg
    rw [ite_eq_right (not_or_intro neg plus)]
    exact runExpDigits exit pg lg (by rw [gg,gf,ge,gd,gc]; exact ptr)

theorem runExponent (exit : HighEpilogue) (p : Point s t u i 0x3563 j (b::xs))
    (live : Live t u) (ptr : gpr u 0 = rawAt j) :
    Complete s t i (j+(b::xs).length) (expSign xs) := by
  obtain ⟨a,ha,ga⟩ := x3563 (CertCursor.start (p.site decimalFound))
  have pa := p.step ha (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [ga] <;> rfl)
  have nextPtr : gpr a 2 = rawAt (j+1) := by
    rw [ga,setReg,ite_eq_left rfl,rawAt_next,ptr]
  obtain ⟨v,put⟩ := x3567 (pa.site decimalFound) (pa.room 88 (.inl rfl))
  obtain ⟨pv,_⟩ := pa.advance put nextPtr
  rw [List.length_cons,show j+(xs.length+1) = j+1+xs.length by omega]
  exact runSign exit pv (by unfold Live; rw [put.regs,ga]; exact live)
    (by rw [put.regs,ga,rawAt_next]; exact congrArg (· + 1) ptr) (by rw [put.regs]; exact nextPtr)

theorem runPlain (exit : HighEpilogue) (p : Point s t u i 0x35bf j xs) (live : Live t u)
    (ptr : gpr u 0 = rawAt j) (info : PlainInfo u neg nz n) :
    Complete s t i (j+xs.length) (Number.plain neg nz n xs) := by
  obtain ⟨a,ha,ga,fa⟩ := x35bf (CertCursor.start (p.site decimalFound))
  obtain ⟨b,hb,gb⟩ := x35c5 ha
  rw [fa,info.count] at hb
  change CertCursor decimalCode u b (if !decide (n ≤ 4300) then 0x3fa6 else 0x35cb) at hb
  unfold Number.plain
  split
  · rename_i ok
    rw [decide_eq_true ok] at hb
    obtain ⟨c,hc,gc⟩ := x35cb hb
    obtain ⟨d,hd,gd⟩ := x35ce hc
    obtain ⟨e,he,ge⟩ := x35d1 hd
    obtain ⟨f,hf,gf⟩ := x35d4 he
    have pf := p.step hf (by
      rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gf,ge,gd,gc,gb,ga] <;> rfl)
    apply pf.finish (by unfold Live; rw [gf,ge,gd,gc,gb,ga]; exact live) (by rw [gf,ge,gd,gc,gb,ga]; exact ptr)
    rw [dword,gf,ge,setReg,ite_eq_left rfl,dword,gd,setReg,ite_eq_left rfl,
      octet,gc,setReg,ite_eq_left rfl,setWidth_mergeGPR8]
    have m : octet b 2 = flag neg := by rw [octet,gb,ga]; exact info.minus
    have z : octet b 8 = flag nz := by rw [octet,gb,ga]; exact info.nonzero
    rw [m,z]
    cases neg <;> cases nz <;> rfl
  · rename_i fail
    rw [decide_eq_false fail] at hb
    have pb := p.step hb (by intro r _; rw [gb,ga])
    exact pb.reply.reject exit

theorem runPower (exit : HighEpilogue) (p : Point s t u i 0x3557 j (b::xs)) (live : Live t u)
    (ptr : gpr u 0 = rawAt j) (byte : octet u 7 = b.toBitVec)
    (mark : (octet u 12 == 46) = frac) (args : frac = false → PlainInfo u neg nz n) :
    Complete s t i (j+(b::xs).length) (power neg nz n frac (b::xs)) := by
  obtain ⟨a,ha,ga⟩ := x3557 (CertCursor.start (p.site decimalFound))
  obtain ⟨c,hc,gc⟩ := x355b ha
  obtain ⟨d,hd,gd,fd⟩ := x355e hc
  obtain ⟨e,he,ge⟩ := x3561 hd
  rw [fd,dword,gc,setReg,ite_eq_left rfl,dword,ga,setReg,ite_eq_left rfl,
    byte,testE] at he
  simp only [power,List.head?_cons,Option.some.injEq,List.tail_cons]
  split
  · rename_i exp
    rw [decide_eq_true exp] at he
    have pe := p.step he (by
      rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [ge,gd,gc,ga] <;> rfl)
    exact runExponent exit pe (by unfold Live; rw [ge,gd,gc,ga]; exact live) (by rw [ge,gd,gc,ga]; exact ptr)
  · rename_i noExp
    rw [decide_eq_false noExp] at he
    obtain ⟨f,hf,gf⟩ := x35b4 he
    obtain ⟨g,hg,gg,fg⟩ := x35b9 hf
    obtain ⟨h,hh,gh⟩ := x35bd hg
    have feq : cond g 4 = frac := by
      rw [fg,octet,gf,ge,gd,gc,ga]; exact mark
    rw [feq] at hh
    have ph := p.step hh (by
      rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gh,gg,gf,ge,gd,gc,ga] <;> rfl)
    have lh : Live t h := (by unfold Live; rw [gh,gg,gf,ge,gd,gc,ga]; exact live)
    have ax : gpr h 0 = rawAt j := by rw [gh,gg,gf,ge,gd,gc,ga]; exact ptr
    cases frac with
    | true => exact ph.finish lh ax (by rw [dword,gh,gg,gf]; rfl)
    | false =>
      have info := args rfl
      apply runPlain exit (neg := neg) (nz := nz) (n := n) ph lh ax
      constructor
      · rw [dword,gh,gg,gf,ge,gd,gc,ga]; exact info.count
      · rw [octet,gh,gg,gf,ge,gd,gc,ga]; exact info.minus
      · rw [octet,gh,gg,gf,ge,gd,gc,ga]; exact info.nonzero

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Numeric
