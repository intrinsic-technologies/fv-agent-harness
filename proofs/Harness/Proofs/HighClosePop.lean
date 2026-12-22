import Harness.Proofs.HighCloseRows
import Harness.Proofs.HighCloseRestart
import Harness.Proofs.HighDocSpaces

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Closing
open Transport (CertWalk CertCursor SafeReturn)
open Doc
open Doc.Close (Closed Posted Counters Restart delimiter movedRange byteWord byteComma)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Tools (ws)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {i j a n d kind : Nat} {xs : Bytes} {b : UInt8}

def Next (s t : X86.State σ) (n i j d a kind : Nat) (b : UInt8) (xs : Bytes) : Prop :=
  if b = 44 ∧ i < 65536 then
    ∃ u, Doc.Begin s u n (i+1) (j+1) (d+1) xs ∧
      Changed t.external u.external (fun k => Restart s k ∨ Moved s k) ∧ CertWalk s u
  else if b = delimiter kind then
    ∃ u, Posted s t u n i (j+1) d a xs ∧ CertWalk s u
  else ∃ u, ReplyDone s u [] ∧ CertWalk s u

variable [Separate σ] [StackModel σ]

theorem check (exit : HighEpilogue) (p : Doc.Close.Parent s t 0x36a7 n i j d (b::xs))
    (top : field32 t.external (nest s d) a) (lo : 0 < a) (lt : a < i)
    (tag : field32 t.external (cell a 0) kind) (ok : kind = 1 ∨ kind = 2)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    Next s t n i j d a kind b xs := by
  obtain ⟨c,hc,gc,fc⟩ := x36a7 (CertCursor.start (p.site reduceFound))
  obtain ⟨e,he,ge⟩ := x36aa hc
  rw [fc,beq_eq_false_iff_ne.mpr p.cursor.neq] at he
  have pe := p.later he.toCursor (by intro r _; rw [ge,gc])
  obtain ⟨f,hf,gf⟩ := x36b0 (CertCursor.start (pe.site reduceFound)) (pe.cursor.rd pe.toInReply)
  rw [pe.cursor.byte] at gf
  obtain ⟨g,hg,gg,fg⟩ := x36b3 hf
  obtain ⟨h,hh,gh⟩ := x36b6 hg
  have ch : dword f 7 = byteWord b := by
    rw [dword,gf,setReg,ite_eq_left rfl,BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_eq]; rfl
  rw [fg,ch,byteComma] at hh
  have ph := pe.later hh.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gh,gg,gf] <;> rfl)
  have path := walk.join (he.cert.join hh.cert)
  unfold Next
  by_cases sep : b = 44
  · rw [decide_eq_true sep] at ph
    have diff : b ≠ delimiter kind := by subst b; rcases ok with rfl|rfl <;> decide
    rw [ite_eq_right diff]
    have ret := comma exit ph safe path
    by_cases room : i < 65536
    · rw [ite_eq_left ⟨sep,room⟩]
      rw [ite_eq_left room] at ret
      obtain ⟨u,start,delta,cert⟩ := ret
      rw [hh.mem,he.mem] at delta
      exact ⟨u,start,delta,cert⟩
    · rw [ite_eq_right (fun h => room h.2)]
      rw [ite_eq_right room] at ret
      exact ret
  · rw [decide_eq_false sep] at ph
    rw [ite_eq_right (fun h => sep h.1)]
    have ret := checkEnd exit ph (by rw [dword,gh,gg]; exact ch)
      (a := a) (by rw [hh.mem,he.mem]; exact top) lo lt
      (kind := kind) (by rw [hh.mem,he.mem]; exact tag) ok safe path
    unfold Posted at ret ⊢
    rw [hh.mem,he.mem] at ret
    exact ret

omit [Separate σ] [StackModel σ] in
theorem Next.back (result : Next s u n i j d a kind b xs)
    (delta : Changed t.external u.external (Moved s)) :
    Next s t n i j d a kind b xs := by
  unfold Next at result ⊢
  split
  · rename_i room
    rw [ite_eq_left room] at result
    obtain ⟨v,start,diff,cert⟩ := result
    exact ⟨v,start,(delta.widen (fun _ h => .inr h)).trans diff,cert⟩
  · rename_i stop
    rw [ite_eq_right stop] at result
    split
    · rename_i ended
      rw [ite_eq_left ended] at result
      obtain ⟨v,⟨closed,diff,link⟩,cert⟩ := result
      exact ⟨v,⟨closed,(delta.widen (fun _ h => .inr h)).trans diff,link⟩,cert⟩
    · rename_i bad
      rw [ite_eq_right bad] at result
      exact result

def PopResult (s t : X86.State σ) (n i j d a kind : Nat) (xs : Bytes) : Prop :=
  match ws xs with
  | [] => ∃ u, ReplyDone s u [] ∧ CertWalk s u
  | b::tail =>
    if b = 44 ∧ i < 65536 then
      ∃ u, Doc.Begin s u n (i+1) (skip j xs + 1) (d+1) tail ∧
        Changed t.external u.external (fun k => Restart s k ∨ Moved s k) ∧ CertWalk s u
    else if b = delimiter kind then
      ∃ u, Posted s t u n i (skip j xs + 1) d a tail ∧ CertWalk s u
    else ∃ u, ReplyDone s u [] ∧ CertWalk s u

def DoneResult (s t : X86.State σ) (n : Nat) (xs : Bytes) : Prop :=
  if ws xs = [] then
    ∃ u, Doc.Core s u 0x3784 n n [] ∧ Changed t.external u.external (Moved s) ∧ CertWalk s u
  else ∃ u, ReplyDone s u [] ∧ CertWalk s u

theorem pop (exit : HighEpilogue) (ro : Constants s.external) (p : Closed s t n i j (d+1) xs)
    (top : field32 t.external (nest s d) a) (lo : 0 < a) (lt : a < i)
    (tag : field32 t.external (cell a 0) kind) (ok : kind = 1 ∨ kind = 2)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    PopResult s t n i j d a kind xs := by
  have q : Doc.Core s t 0x367e n j xs := p.toCore
  obtain ⟨c,hc,gc⟩ := x367e (CertCursor.start (q.site reduceFound))
  obtain ⟨e,he,ge,fe⟩ := x3681 hc
  obtain ⟨f,hf,gf⟩ := x3684 he
  rw [fe,gc,setReg,ite_eq_right (by decide : (0 : Reg) ≠ 15),
    setReg,ite_eq_right (by decide : (9 : Reg) ≠ 15)] at hf
  have pf := q.later hf.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gf,ge,gc] <;> rfl)
  cases xs with
  | nil =>
    rw [p.cursor.eq,decide_eq_false (Nat.lt_irrefl _)] at pf
    obtain ⟨g,hg,gg,fg⟩ := x36a7 (CertCursor.start (pf.site reduceFound))
    obtain ⟨h,hh,gh⟩ := x36aa hg
    rw [fg,pf.cursor.eq,beq_self_eq_true] at hh
    have ph := pf.later hh.toCursor (by intro r _; rw [gh,gg])
    exact Checked.InReply.reject ⟨ph.toInReply,safe,walk.join (hf.cert.join hh.cert)⟩ exit
  | cons z zs =>
    rw [decide_eq_true p.cursor.less] at pf
    obtain ⟨u,sk,walkU⟩ := Checked.skipClose ro pf.toInReply pf.cursor (walk.join hf.cert)
    have flags : Doc.Flags u n := pf.regs.move (by
      rintro _ (rfl|rfl|rfl|rfl|rfl) <;> exact sk.stable _ (by decide) (by decide) (by decide))
    have pu : Doc.Core s u (if ws (z::zs) = [] then 0x36a2 else 0x36a7) n
        (skip j (z::zs)) (ws (z::zs)) := ⟨sk.toInReply,flags,sk.cursor,skip_len.trans p.lenRaw⟩
    have diff := sk.diff
    rw [hf.mem] at diff
    unfold PopResult
    cases eq : ws (z::zs) with
    | nil =>
      rw [eq,ite_eq_left rfl] at pu
      obtain ⟨v,hv,gv⟩ := x36a2 (CertCursor.start (pu.site reduceFound))
      have pv := pu.later hv.toCursor (by intro r _; rw [gv])
      exact Checked.InReply.reject ⟨pv.toInReply,safe,walkU.join hv.cert⟩ exit
    | cons y ys =>
      rw [ite_eq_right (by rw [eq]; exact List.cons_ne_nil _ _),eq] at pu
      have par : Doc.Close.Parent s u 0x36a7 n i (skip j (z::zs)) d (y::ys) :=
        ⟨pu,p.counters.move p.args diff (movedRange s),
          by rw [sk.stable 15 (by decide) (by decide) (by decide),gf,ge,gc]; exact p.dep,
          p.more,by rw [sk.stable 2 (by decide) (by decide) (by decide),gf,ge,gc]; exact p.rawReg⟩
      have := p.args.localNat 88 (by decide)
      have := p.args.depth
      have := p.more
      have := p.high
      have := nestNat p.args (by omega : d < 64)
      have := cell_nat (k := 0) (by omega : a ≤ 65536) (by decide)
      have keep : field32 u.external (nest s d) a := by
        rw [field32,diff.load _ _ (by omega) (by unfold Moved Doc.pos SpanAt; intros; omega)]
        exact top
      have name : field32 u.external (cell a 0) kind := by
        rw [field32,diff.load _ _ (by omega) (by unfold Moved Doc.pos SpanAt; intros; omega)]
        exact tag
      exact (check exit par keep lo lt name ok safe walkU).back diff

theorem done (exit : HighEpilogue) (ro : Constants s.external) (p : Closed s t n i j 0 xs)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    DoneResult s t n xs := by
  have q : Doc.Core s t 0x3755 n j xs := p.toCore
  obtain ⟨a,ha,ga,fa⟩ := x3755 (CertCursor.start (q.site reduceFound))
  obtain ⟨b,hb,gb⟩ := x3758 ha
  rw [fa] at hb
  have pb := q.later hb.toCursor (by intro r _; rw [gb,ga])
  cases xs with
  | nil =>
    rw [p.cursor.eq,decide_eq_false (Nat.lt_irrefl _)] at pb
    have eq : j = n := p.lenRaw
    subst j
    obtain ⟨c,hc,gc⟩ := x3778 (CertCursor.start (pb.site reduceFound))
    obtain ⟨d,hd,gd,fd⟩ := x377b hc
    obtain ⟨e,he,ge⟩ := x377e hd
    rw [fd,gc,setReg,ite_eq_right (by decide : (0 : Reg) ≠ 15),
        setReg,ite_eq_right (by decide : (9 : Reg) ≠ 15),
      pb.cursor.eq,beq_self_eq_true] at he
    have pe := pb.later he.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [ge,gd,gc] <;> rfl)
    exact ⟨e,pe,by rw [he.mem,hb.mem]; exact .refl,walk.join (hb.cert.join he.cert)⟩
  | cons x xs =>
    rw [decide_eq_true p.cursor.less] at pb
    obtain ⟨c,hc,gc⟩ := x375a (CertCursor.start (pb.site reduceFound))
    have pc := pb.later hc.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gc] <;> rfl)
    obtain ⟨u,sk,walkU⟩ := Checked.skipDone ro pc.toInReply pc.cursor (by rw [gc]; rfl)
      (walk.join (hb.cert.join hc.cert))
    have pu := sk.core pc.regs pc.lenRaw
    have ch := sk.diff
    rw [hc.mem,hb.mem] at ch
    unfold DoneResult
    split
    · rename_i empty
      have pos : skip j (x::xs) = n := by rw [skip,empty,List.length_nil,Nat.sub_zero,p.lenRaw]
      rw [ite_eq_left empty,empty,pos] at pu
      obtain ⟨v,hv,gv⟩ := x3776 (CertCursor.start (pu.site reduceFound))
      exact ⟨v,pu.later hv.toCursor (by intro r _; rw [gv]),by rw [hv.mem]; exact ch,walkU.join hv.cert⟩
    · rename_i leftover
      rw [ite_eq_right leftover] at pu
      have ne : gpr u 0 ≠ gpr u 9 := by
        have cur := pu.cursor
        cases h : ws (x::xs) with
        | nil => exact False.elim (leftover h)
        | cons => rw [h] at cur; exact cur.neq
      obtain ⟨e,he,ge⟩ := x3778 (CertCursor.start (pu.site reduceFound))
      obtain ⟨f,hf,gf,ff⟩ := x377b he
      obtain ⟨g,hg,gg⟩ := x377e hf
      rw [ff,ge,setReg,ite_eq_right (by decide : (0 : Reg) ≠ 15),
        setReg,ite_eq_right (by decide : (9 : Reg) ≠ 15),
        beq_eq_false_iff_ne.mpr ne] at hg
      have pg := pu.later hg.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gg,gf,ge] <;> rfl)
      rw [BitVec.xor_self] at ge
      obtain ⟨v,ret,_,cert⟩ := exit (bs := []) pg.toInReply (by rw [dword,gg,gf,ge]; rfl)
        Resident.nil safe (walkU.join hg.cert)
      exact ⟨v,ret,cert⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Closing
