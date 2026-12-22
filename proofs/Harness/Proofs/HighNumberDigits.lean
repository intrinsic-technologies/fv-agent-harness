import Harness.Proofs.HighNumberWholeOps
import Harness.Proofs.HighNumberFractionOps
import Harness.Proofs.HighNumberExponentOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Numeric
open _root_.JobChannel.Harness
open Provider (digitByte)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Transport (CertWalk CertCursor SafeReturn)
open Number (Live Finish rest Fixed Preserved digitTest plusZero)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {i j pc next stop k : Nat} {b : UInt8} {z : Word} {xs : Bytes}

def Complete (s t : X86.State σ) (i stop : Nat) : Number.Piece → Prop
  | none => ∃ u, ReplyDone s u [] ∧ CertWalk s u
  | some (k,xs) => ∃ u, Finish s t u i (stop - xs.length) k ∧ CertWalk s u

structure Point (s t u : X86.State σ) (i pc j : Nat) (xs : Bytes) : Prop
    extends Number.Point s t u i pc j xs where
  safe : SafeReturn (stackTop s)
  cert : CertWalk s u

theorem Point.reply (p : Point s t u i pc j xs) : Checked.InReply s u pc 0 :=
  ⟨p.toInReply,p.safe,p.cert⟩

theorem Point.step (p : Point s t u i pc j xs)
    (q : CertCursor decimalCode u v next) (keep : Number.Stable u v) : Point s t v i next j xs :=
  ⟨p.toPoint.step q.toCursor keep,p.safe,p.cert.join q.cert⟩

theorem Point.finish (p : Point s t u i 0x3602 j xs) (live : Live t u)
    (head : gpr u 0 = rawAt j) (kind : dword u 7 = BitVec.ofNat 32 k) :
    Complete s t i (j+xs.length) (some (k,xs)) := by
  rw [Complete,Nat.add_sub_cancel]
  refine ⟨u,⟨p.deltaNum,p.ptr,head,?_,.inl ⟨p.toInReply,kind⟩⟩,p.cert⟩
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    first | exact live.1 | exact live.2 | exact p.kept _ (by simp)

variable [Separate σ]

theorem Point.advance (p : Point s t u i pc j (b::xs))
    (put : Checked.PutBlock u v next (gpr u 5 + (-88#64)) z) (eq : z = rawAt (j+1)) :
    Point s t v i next (j+1) xs ∧ Changed u.external v.external (SpanAt (frameAt s 88) 8) := by
  obtain ⟨q,ch⟩ := p.toPoint.advance put.toPutBlock eq
  exact ⟨⟨q,p.safe,p.cert.join (.one put.cert)⟩,ch⟩

theorem Point.spill (p : Point s t u i pc j xs)
    (put : Checked.PutBlock u v next (gpr u 5 + (-56#64)) z) :
    Point s t v i next j xs ∧ memLoad v.external (frameAt s 56) 64 = z := by
  obtain ⟨q,saved⟩ := p.toPoint.spill put.toPutBlock
  exact ⟨⟨q,p.safe,p.cert.join (.one put.cert)⟩,saved⟩

structure Block (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] (pos temp : Reg)
    (pc pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 stop : Nat) : Prop where
  free : pos ≠ temp ∧ ¬ Preserved pos ∧ ¬ Preserved temp
  load : ∀ {o u : X86.State σ}, CertCursor decimalCode o u pc → DataReadable u (gpr u pos + 0) 1 →
    ∃ v, CertCursor decimalCode o v pc1 ∧
      gpr v = setReg (gpr u) temp (mergeGPR 8 (memLoad u.external (gpr u pos + 0) 8) (gpr u temp))
  add : ∀ {o u : X86.State σ}, CertCursor decimalCode o u pc1 →
    ∃ v, CertCursor decimalCode o v pc2 ∧
      gpr v = setReg (gpr u) temp (mergeGPR 8 (octet u temp + 0xd0) (gpr u temp))
  cmp : ∀ {o u : X86.State σ}, CertCursor decimalCode o u pc2 →
    ∃ v, CertCursor decimalCode o v pc3 ∧ gpr v = gpr u ∧
      cond v 7 = !decide ((octet u temp).toNat ≤ ((0x9 : BitVec 8)).toNat)
  branch : ∀ {o u : X86.State σ}, CertCursor decimalCode o u pc3 →
    ∃ v, CertCursor decimalCode o v (if cond u 7 then stop else pc4) ∧ gpr v = gpr u
  inc : ∀ {o u : X86.State σ}, CertCursor decimalCode o u pc4 →
    ∃ v, CertCursor decimalCode o v pc5 ∧ gpr v = setReg (gpr u) pos (gpr u pos + 1)
  save : ∀ {u : X86.State σ}, Binary.Site decimalCode u pc5 →
    DataWritable u (gpr u 5 + (-88#64)) 8 →
    ∃ v, Checked.PutBlock u v pc6 (gpr u 5 + (-88#64)) (gpr u pos)
  limit : ∀ {o u : X86.State σ}, CertCursor decimalCode o u pc6 →
    ∃ v, CertCursor decimalCode o v pc7 ∧ gpr v = gpr u ∧ cond v 5 = !(gpr u pos == gpr u 9)
  jump : ∀ {o u : X86.State σ}, CertCursor decimalCode o u pc7 →
    ∃ v, CertCursor decimalCode o v (if cond u 5 then pc else pc8) ∧ gpr v = gpr u
  close : ∀ {o u : X86.State σ}, CertCursor decimalCode o u pc8 →
    ∃ v, CertCursor decimalCode o v stop ∧ gpr v = setReg (gpr u) pos (gpr u 9)

variable {pos temp : Reg} {p1 p2 p3 p4 p5 p6 p7 p8 : Nat}

theorem Block.digits (block : Block σ pos temp pc p1 p2 p3 p4 p5 p6 p7 p8 stop)
    (p : Point s t u i pc j (b::xs)) (atPtr : gpr u pos = rawAt j) :
    ∃ v, Point s t v i stop (j+Number.width (b::xs)) (rest (b::xs)) ∧
      gpr v pos = rawAt (j+Number.width (b::xs)) ∧ Fixed u v pos temp ∧
      Changed u.external v.external (SpanAt (frameAt s 88) 8) := by
  generalize hm : xs.length = m
  induction m generalizing xs b j u
  all_goals
    obtain ⟨l,hl,gl⟩ := block.load (CertCursor.start (p.site decimalFound))
      (by rw [atPtr,plusZero]; exact p.byte.1)
    obtain ⟨a,ha,ga⟩ := block.add hl
    obtain ⟨c,hc,gc,flag⟩ := block.cmp ha
    obtain ⟨d,hd,gd⟩ := block.branch hc
    have test : cond c 7 = !digitByte b := by
      rw [flag,octet,ga,setReg,ite_eq_left rfl,setWidth_mergeGPR8,
        octet,gl,setReg,ite_eq_left rfl,setWidth_mergeGPR8,atPtr,plusZero,p.byte.2]
      exact congrArg (!·) (digitTest b)
    have kd : Fixed u d pos temp := by
      intro r _ h
      simp only [gd,gc,ga,gl,setReg,ite_eq_right h]
    have pd : gpr d pos = rawAt j := by
      rw [gd,gc,ga,setReg,ite_eq_right block.free.1,gl,setReg,ite_eq_right block.free.1,atPtr]
    cases eq : digitByte b with
    | false =>
      rw [test,eq] at hd
      simp only [Number.width,rest,List.takeWhile,List.dropWhile,eq,
        List.length_nil,Nat.add_zero]
      exact ⟨d,p.step hd (kd.stable block.free),pd,kd,by rw [hd.mem]; exact Changed.refl⟩
    | true =>
      rw [test,eq] at hd
      obtain ⟨e,he,ge⟩ := block.inc hd
      have ke : Fixed u e pos temp := by
        intro r x y
        rw [ge,setReg,ite_eq_right x,kd r x y]
      have pe := p.step he (ke.stable block.free)
      obtain ⟨f,w⟩ := block.save (pe.site decimalFound) (pe.room 88 (.inl rfl))
      have posEq : gpr e pos = rawAt (j+1) := by
        rw [ge,setReg,ite_eq_left rfl,pd,rawAt_next]
      obtain ⟨pf,ch⟩ := pe.advance w posEq
      rw [he.mem] at ch
      obtain ⟨g,hg,gg,fl⟩ := block.limit (CertCursor.start (pf.site decimalFound))
      obtain ⟨h,hh,gh⟩ := block.jump hg
      rw [fl,show gpr f pos = rawAt (j+1) by rw [w.regs,posEq]] at hh
      have posF : gpr f pos = rawAt (j+1) := by rw [w.regs,posEq]
      have turn : Number.width (b::xs) = Number.width xs + 1 ∧ rest (b::xs) = rest xs := by
        simp [Number.width,rest,List.takeWhile,eq]
      rw [turn.1,turn.2,show j+(Number.width xs + 1) = j+1+Number.width xs by omega]
      cases xs with
      | nil =>
        rw [pf.last] at hh
        simp only [List.length_nil,Nat.add_zero,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hh
        obtain ⟨v,hv,gv⟩ := block.close hh
        have kv : Fixed f v pos temp := by
          intro r x _
          rw [gv,setReg,ite_eq_right x,gh,gg]
        refine ⟨v,pf.step hv (kv.stable block.free),?_,?_,?_⟩
        · rw [gv,setReg,ite_eq_left rfl,gh,gg,pf.last]; rfl
        · intro r x y
          rw [kv r x y,w.regs,ke r x y]
        · rw [hv.mem]; exact ch
      | cons b' bs =>
        rw [beq_eq_false_iff_ne.mpr pf.ne] at hh
        have kh : Fixed f h pos temp := by intro r _ _; rw [gh,gg]
        have ph : Point s t h i pc (j+1) (b'::bs) := pf.step hh (kh.stable block.free)
        have head : gpr h pos = rawAt (j+1) := by rw [gh,gg,posF]
        rw [List.length_cons] at hm
        first
        | contradiction
        | rename_i m ih
          obtain ⟨v,q,ptr,keep,delta⟩ := ih ph head (by omega)
          refine ⟨v,q,ptr,?_,?_⟩
          · intro r x y
            rw [keep r x y,gh,gg,w.regs,ke r x y]
          · rw [hh.mem] at delta; exact ch.trans delta

omit [Separate σ] in
theorem wholeBlock : Block σ 7 6 0x34c0 0x34c3 0x34c7 0x34cb 0x34cd 0x34d0 0x34d4 0x34d7 0x34d9 0x34dc :=
  ⟨by unfold Preserved; decide,x34c0,x34c3,x34c7,x34cb,x34cd,x34d0,x34d4,x34d7,x34d9⟩

omit [Separate σ] in
theorem fractionBlock : Block σ 0 10 0x3518 0x351b 0x351f 0x3523 0x3525 0x3528 0x352c 0x352f 0x3531 0x3534 :=
  ⟨by unfold Preserved; decide,x3518,x351b,x351f,x3523,x3525,x3528,x352c,x352f,x3531⟩

omit [Separate σ] in
theorem exponentBlock : Block σ 7 6 0x3590 0x3593 0x3597 0x359b 0x359d 0x35a0 0x35a4 0x35a7 0x35a9 0x35ac :=
  ⟨by unfold Preserved; decide,x3590,x3593,x3597,x359b,x359d,x35a0,x35a4,x35a7,x35a9⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Numeric
