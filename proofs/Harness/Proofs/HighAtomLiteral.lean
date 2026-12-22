import Harness.Proofs.HighAtomValueOps
import Harness.Proofs.HighAtomKind
import Harness.Proofs.HighDocReject

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.AtomWalk
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Tools (ws)
open Transport (CertWalk CertCursor SafeReturn)
open Doc
open Doc.Atom (Lit Branch Keyword WordAt Arrived AtGate letters wordBytes wordAt wordTag
  wordPin charCmp charNe pcNext character)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {n i j a d : Nat} {xs : Bytes} {b : UInt8} {z : UInt8} {bs : Bytes}

variable [Separate σ] [StackModel σ]

theorem checkChar (p : Lit s t 0x33fa n i j b xs) (reg : octet t 7 = z.toBitVec)
    (ascii : z < 128)
    (exit : HighEpilogue) (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    match xs with
    | [] => ∃ u, ReplyDone s u [] ∧ CertWalk s u
    | x::tail =>
      if z = x then ∃ u, Lit s u 0x341b n i (j+1) b tail ∧ gpr u 2 = gpr t 2 ∧
        Changed t.external u.external (Moved s) ∧ CertWalk s u
      else ∃ u, ReplyDone s u [] ∧ CertWalk s u := by
  obtain ⟨a,ha,ga,fa⟩ := x33fa (CertCursor.start (p.site atomFound))
  obtain ⟨d,hd,gd⟩ := x33fd ha
  rw [fa] at hd
  have pd := p.step hd.toCursor (by intro r _ _ _; rw [gd,ga])
  cases xs with
  | nil =>
    rw [p.cursor.eq,beq_self_eq_true] at pd
    exact Checked.reject pd.toInReply exit safe (walk.join hd.cert)
  | cons x tail =>
    rw [beq_eq_false_iff_ne.mpr p.cursor.neq] at pd
    change Lit s d 0x3403 n i j b (x::tail) at pd
    obtain ⟨e,he,ge⟩ := x3403 (CertCursor.start (pd.site atomFound))
    have pe := pd.step he.toCursor (by intro r _ h _; rw [ge,setReg,ite_eq_right h])
    obtain ⟨f,hf,gf⟩ := x3407 he (pe.cursor.rd pe.toInReply)
    obtain ⟨g,hg,gg,fg⟩ := x340b hf
    obtain ⟨h,hh,gh⟩ := x340e hg
    have ex : dword f 8 = (extByte x).setWidth 32 := by
      rw [dword,gf,pe.cursor.byte,ext_eq]; rfl
    have char : octet d 7 = z.toBitVec := by rw [octet,gd,ga]; exact reg
    have ez : dword f 7 = z.toBitVec.setWidth 32 := by
      rw [dword,gf,ge,char,charCmp z ascii]
      exact (BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)).trans (BitVec.setWidth_eq _)
    rw [fg,ex,ez,eqExt,show decide (x = z) = decide (z = x) by simp [eq_comm]] at hh
    have ph := pd.step hh.toCursor (by intro r _ h7 h8; rw [gh,gg,gf,setReg,ite_eq_right h8,
      ge,setReg,ite_eq_right h7])
    simp only
    split
    · rename_i yes
      rw [decide_eq_true yes] at ph
      change Lit s h 0x3414 n i j b (x::tail) at ph
      obtain ⟨l,hl,gl⟩ := x3414 (CertCursor.start (ph.site atomFound))
      have pl := ph.toInReply.later hl.toCursor (by rw [gl]; rfl) (by rw [gl]; rfl)
        (by rw [gl]; rfl)
      obtain ⟨u,w⟩ := x3417 (pl.site atomFound) (wrSlot pl (k := 88)
        (by rw [pl.bp]; rfl) (by decide) (by decide))
      obtain ⟨pu,r,same⟩ := consume ph.toInReply ph.cursor hl.toCursor (by rw [gl]; rfl)
        (by intro y ne; rw [gl,setReg,ite_eq_right ne]) w.toPutBlock
      have flags := ph.regs.move (u := u) (by
        intro l h
        rcases h with
          rfl|rfl|rfl|rfl|rfl <;> exact same _ (by decide))
      have len := p.lenRaw
      rw [List.length_cons] at len
      have diff := pu.diff
      rw [hh.mem,hd.mem] at diff
      exact ⟨u,⟨⟨pu.toInReply,flags,r,by omega⟩,(same 15 (by decide)).trans ph.index,
        by rw [octet,same 6 (by decide)]; exact ph.first⟩,
        by rw [same 2 (by decide),gh,gg,gf,ge,gd,ga]; rfl,diff,
        (((walk.join hd.cert).join hh.cert).join hl.cert).join (.one w.cert)⟩
    · rename_i no
      rw [decide_eq_false no] at ph
      exact Checked.reject ph.toInReply exit safe ((walk.join hd.cert).join hh.cert)

omit [StackModel σ] in
theorem readChar (ro : Constants s.external) (p : Lit s t 0x341b n i j b xs)
    (ptr : gpr t 2 = pcAt a) (pin : RoSlice a (z::bs)) :
    ∃ u, Lit s u (if z = 0 then 0x3426 else 0x33fa) n i j b xs ∧
      gpr u 2 = pcAt (a+1) ∧ octet u 7 = z.toBitVec ∧ u.external = t.external ∧ CertWalk t u := by
  obtain ⟨rd,byte⟩ := character (p.constants ro) pin ptr
  obtain ⟨c,hc,gc⟩ := x341b (CertCursor.start (p.site atomFound)) rd
  obtain ⟨e,he,ge⟩ := x341e hc
  obtain ⟨f,hf,gf,ff⟩ := x3421 he
  obtain ⟨u,hu,gu⟩ := x3424 hf
  have char : octet e 7 = z.toBitVec := by
    rw [octet,ge,setReg,ite_eq_right (by decide),gc,setReg,ite_eq_left rfl,setWidth_mergeGPR8,byte]
  rw [ff,char] at hu
  have pu := p.step hu.toCursor (by intro r h2 h7 _; rw [gu,gf,ge,setReg,ite_eq_right h2,
    gc,setReg,ite_eq_right h7])
  refine ⟨u,?_,by rw [gu,gf,ge,setReg,ite_eq_left rfl,gc,setReg,ite_eq_right (by decide),ptr]; exact pcNext a,by rw [octet,gu,gf]; exact char,hu.mem,hu.cert⟩
  split
  · next h => subst z; exact pu
  · next h => rw [charNe h] at pu; exact pu

def LetterResult (s t : X86.State σ) (n i : Nat) (b : UInt8) : Option Bytes → Prop
  | none => ∃ u, ReplyDone s u [] ∧ CertWalk s u
  | some tail => ∃ u, Lit s u 0x3426 n i (n-tail.length) b tail ∧
      Changed t.external u.external (Moved s) ∧ CertWalk s u

theorem runLetters (ro : Constants s.external) (p : Lit s t 0x33fa n i j b xs)
    (ptr : gpr t 2 = pcAt (a+1)) (reg : octet t 7 = z.toBitVec)
    (h : WordAt a (z::bs))
    (exit : HighEpilogue) (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    LetterResult s t n i b (letters (z::bs) xs) := by
  induction bs generalizing a j t z xs with
  | nil =>
    have test := checkChar p reg (h.ok z List.mem_cons_self).2 exit safe walk
    cases xs with
    | nil => exact test
    | cons x tail =>
      simp only [letters] at test ⊢
      split
      · rename_i yes
        rw [ite_eq_left yes] at test
        obtain ⟨u,pu,eq,d,cu⟩ := test
        obtain ⟨v,pv,_,_,mem,cv⟩ := readChar (z := 0) (bs := []) ro pu (eq.trans ptr) h.more.pin
        have := pu.lenRaw
        rw [LetterResult,show n-tail.length = j+1 by omega]
        exact ⟨v,pv,by rw [mem]; exact d,cu.join cv⟩
      · rename_i ne
        rw [ite_eq_right ne] at test
        exact test
  | cons c bs ih =>
    have test := checkChar p reg (h.ok z List.mem_cons_self).2 exit safe walk
    cases xs with
    | nil => exact test
    | cons x tail =>
      simp only [letters] at test ⊢
      split
      · rename_i yes
        rw [ite_eq_left yes] at test
        obtain ⟨u,pu,eq,d,cu⟩ := test
        obtain ⟨v,pv,ptr',reg',mem,cv⟩ := readChar (z := c) (bs := bs ++ [0]) ro pu
          (eq.trans ptr) (by have pin := h.more.pin; rw [List.cons_append] at pin; exact pin)
        rw [ite_eq_right (h.more.ok c List.mem_cons_self).1] at pv
        have result := ih pv ptr' reg' h.more (cu.join cv)
        generalize letters (c::bs) tail = out at result ⊢
        cases out with
        | none => exact result
        | some rest =>
          obtain ⟨w,pw,dw,cw⟩ := result
          rw [mem] at dw
          exact ⟨w,pw,d.trans dw,cw⟩
      · rename_i ne
        rw [ite_eq_right ne] at test
        exact test

omit [StackModel σ] in
theorem chooseWord (p : Lit s t 0x33ca n i j b xs) (valid : Keyword b) :
    ∃ u, Lit s u 0x33ef n i j b xs ∧ u.external = t.external ∧ gpr u 2 = pcAt (wordAt b) ∧ CertWalk t u := by
  obtain ⟨a,ha,ga,fa⟩ := x33ca (CertCursor.start (p.site atomFound))
  obtain ⟨c,hc,gc,fc⟩ := x33ce ha
  obtain ⟨e,he,ge,fe⟩ := x33d5 hc
  obtain ⟨f,hf,gf⟩ := x33dc he
  obtain ⟨g,hg,gg,fg⟩ := x33e0 hf
  obtain ⟨h,hh,gh,fh⟩ := x33e4 hg
  obtain ⟨u,hu,gu⟩ := x33eb hh
  have pf := p.step hf.toCursor (by intro r h2 h7 _; simp only [gf,ge,gc,ga,setReg,
    ite_eq_right h2,ite_eq_right h7])
  have pu := p.step hu.toCursor (by intro r h2 h7 _; simp only [gu,gh,gg,gf,ge,gc,ga,setReg,
    ite_eq_right h2,ite_eq_right h7])
  refine ⟨u,pu,hu.mem,?_,hu.cert⟩
  rw [gu,fh,fg,pf.first,gh,gg,gf,fe,fc,fa,p.first,ge,gc]
  rcases valid with rfl|rfl|rfl <;> rfl

theorem enterWord (ro : Constants s.external) (p : Lit s t 0x33ef n i j b xs)
    (ptr : gpr t 2 = pcAt a) (pin : WordAt a (z::bs))
    (exit : HighEpilogue) (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    LetterResult s t n i b (letters (z::bs) xs) := by
  have slice := pin.pin
  rw [List.cons_append] at slice
  obtain ⟨rd,val⟩ := character (p.constants ro) slice ptr
  obtain ⟨c,hc,gc⟩ := x33ef (CertCursor.start (p.site atomFound)) rd
  obtain ⟨e,he,ge,fe⟩ := x33f2 hc
  obtain ⟨f,hf,gf⟩ := x33f5 he
  have byte : octet c 7 = z.toBitVec := by
    rw [octet,gc,setReg,ite_eq_left rfl,setWidth_mergeGPR8,val]
  rw [fe,byte,charNe (pin.ok z List.mem_cons_self).1] at hf
  obtain ⟨u,hu,gu⟩ := x33f7 hf
  have pu := p.step hu.toCursor (by intro r h2 h7 _; simp only [gu,gf,ge,gc,setReg,
    ite_eq_right h2,ite_eq_right h7])
  have result := runLetters ro pu (by rw [gu,gf,ge,gc,setReg,ite_eq_left rfl,setReg,
    ite_eq_right (by decide),ptr,pcNext]) (by rw [octet,gu,gf,ge]; exact byte) pin
    exit safe (walk.join hu.cert)
  unfold LetterResult at result ⊢
  rw [hu.mem] at result
  exact result

theorem literalRun (ro : Constants s.external) (p : Branch s t 0x33ca n i j d b xs)
    (valid : Keyword b) (exit : HighEpilogue) (safe : SafeReturn (stackTop s))
    (walk : CertWalk s t) :
    LetterResult s t n i b (letters (wordBytes b) (b::xs)) := by
  obtain ⟨u,pu,mem,ptr,cu⟩ := chooseWord ⟨p.toCore,p.index,p.first⟩ valid
  have pin := wordPin b
  have result : LetterResult s u n i b (letters (wordBytes b) (b::xs)) := by
    generalize eq : wordBytes b = bytes at pin ⊢
    cases bytes with
    | nil => rcases valid with rfl|rfl|rfl <;> contradiction
    | cons z bs => exact enterWord ro pu ptr pin exit safe (walk.join cu)
  unfold LetterResult at result ⊢
  rw [mem] at result
  exact result

private theorem literalTag (p : Lit s t 0x3426 n i j b xs) (valid : Keyword b) :
    ∃ u, Arrived s u n i j (wordTag b) xs ∧ u.external = t.external ∧ CertWalk t u := by
  obtain ⟨a,ha,ga⟩ := x3426 (CertCursor.start (p.site atomFound))
  obtain ⟨c,hc,gc,fc⟩ := x3428 ha
  obtain ⟨e,he,ge⟩ := x342c hc
  obtain ⟨f,hf,gf⟩ := x3430 he
  obtain ⟨g,hg,gg,fg⟩ := x3433 hf
  obtain ⟨h,hh,gh,fh⟩ := x3437 hg
  obtain ⟨y,hy,gy⟩ := x343c hh
  obtain ⟨u,hu,gu⟩ := x343f hy
  have pu := p.step hu.toCursor (by
    intro r h2 h7 _
    simp only [gu,gy,gh,gg,gf,ge,gc,ga,setReg,ite_eq_right h2,ite_eq_right h7])
  have first : octet a 6 = b.toBitVec := by rw [octet,ga]; exact p.first
  have again : octet f 6 = b.toBitVec := by rw [octet,gf,ge,gc,ga]; exact p.first
  have zero : gpr c 7 = 0 := by rw [gc,ga,BitVec.xor_self]; rfl
  have tag : dword u 7 = BitVec.ofNat 32 (wordTag b) := by
    rw [dword,gu,gy,setReg,ite_eq_left rfl,fh,fg,again,
      dword,dword,gh,setReg,ite_eq_left rfl,setReg,gg,gf,
      setReg,ite_eq_left rfl,dword,ge,setReg,ite_eq_left rfl,fc,first,zero]
    rcases valid with rfl|rfl|rfl <;> rfl
  exact ⟨u,⟨pu.toCore,pu.index,tag⟩,hu.mem,hu.cert⟩

theorem keyword (ro : Constants s.external) (p : Branch s t 0x33ca n i j d b xs)
    (valid : Keyword b) (exit : HighEpilogue) (safe : SafeReturn (stackTop s))
    (walk : CertWalk s t) :
    match letters (wordBytes b) (b::xs) with
    | none => ∃ u, ReplyDone s u [] ∧ CertWalk s u
    | some tail => ∃ u, AtGate s u 0x365c n i (n-(ws tail).length) (ws tail) ∧
        field32 u.external (cell i 0) (wordTag b) ∧ Changed t.external u.external (Number.Writes s i) ∧
        CertWalk s u := by
  have run := literalRun ro p valid exit safe walk
  cases eq : letters (wordBytes b) (b::xs) with
  | none => rw [eq] at run; exact run
  | some tail =>
    rw [eq] at run
    obtain ⟨a,pa,delta,ca⟩ := run
    obtain ⟨c,pc,mem,cc⟩ := literalTag pa valid
    obtain ⟨e,pe,ce⟩ := storeKind ro pc p.saved.low p.saved.high (ca.join cc)
    have small : wordTag b < 32 := by unfold wordTag; split <;> first | decide | split <;> decide
    have large : ¬wordTag b ≤ 2 := by unfold wordTag; split <;> first | decide | split <;> decide
    obtain ⟨u,pu,keep,_,cu⟩ := gate pe small ce
    rw [ite_eq_right large] at pu
    refine ⟨u,pu,by rw [keep]; exact pe.tag,?_,cu⟩
    rw [keep]
    have left : Changed t.external c.external (Number.Writes s i) := by
      rw [mem]
      exact delta.widen (fun _ h => .inl h)
    exact left.trans (pe.diff.widen (fun _ h => h.elim (fun f => .inr (.inr f)) (fun m => .inl m)))

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.AtomWalk
