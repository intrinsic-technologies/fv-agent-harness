import Harness.Proofs.ProcessService.HighQuoteSpec
import Harness.Proofs.ProcessService.HighQuoteOps
import Harness.Proofs.ProcessService.HighQuoteOutput

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Quote
open Transport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}
open _root_.JobChannel.Harness.Tools
open ToolsArgs (hex4 HexResult escapeByte encodeScalar stringLoop)
variable {b z : UInt8} {out tail left : Bytes} {fuel : Nat} {y : Word}

structure Frame (s t : X86.State σ) (pc : Nat) (P : Nat → Prop) : Prop
    extends Decode.Callee s t pc P where
  safe : SafeReturn (stackTop s)
  cert : CertWalk s t

theorem Frame.later (p : Frame s t i P) (q : CertCursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) : Frame s u j P :=
  ⟨p.toCallee.later q.toCursor bp sp,p.safe,p.cert.join q.cert⟩

theorem Frame.widen (p : Frame s t i P) (inc : ∀ j, P j → Q j) : Frame s t i Q :=
  ⟨p.toCallee.widen inc,p.safe,p.cert⟩

theorem Frame.store [Separate σ] (p : Frame s t pc P) {bits : Nat} {value : BitVec bits}
    (w : Checked.PutBlock t u j x value) (whereAt : Area x (bits/8))
    (fit : ∀ k, SpanAt x (bits/8) k → LocalSpan s P k) (whole : bits%8 = 0) (small : bits ≤ 128) :
    Frame s u j P ∧ Changed t.external u.external (SpanAt x (bits/8)) ∧
      memLoad u.external x bits = value := by
  obtain ⟨q,d,atX⟩ := p.toCallee.store w.toPutBlock whereAt fit whole small
  exact ⟨⟨q,p.safe,p.cert.join (.one w.cert)⟩,d,atX⟩

theorem Frame.enter [Separate σ] (args : CalleeArgs s) (pa : Saving c s t i 6)
    (bp : gpr t 5 = slotSP s 1) (w : Pushed t u j x)
    (safe : SafeReturn (stackTop s)) (edge : CertStep t u) : Frame s u j Nowhere :=
  ⟨Callee.enter args pa.toSaving bp w,safe,pa.cert.join (.one edge)⟩

structure QuoteAt (s t : X86.State σ) (pc i k : Nat) (xs out : Bytes) : Prop
    extends Frame s t pc (QuoteWrites s i k) where
  info : QuoteArgs s
  fit : i + 1 + out.length ≤ k
  limit : k + xs.length ≤ 4194304
  source : Resident t.external (rawAt k) xs
  here : memLoad t.external (gpr s 7+8) 64 = rawAt k
  last : memLoad t.external (gpr s 7+16) 64 = rawAt (k+xs.length)
  offset : field32 t.external (gpr s 6) (i+1)
  bytes : Resident t.external (tokenAt i) out

structure Reading (s t : X86.State σ) (pc i k : Nat) (xs out : Bytes) : Prop
    extends QuoteAt s t pc i k xs out where
  cur : gpr t 3 = gpr s 7
  dst : gpr t 13 = emitAt i out
  zero : gpr t 12 = 0

structure Scanning (s t : X86.State σ) (pc i k : Nat) (xs out : Bytes) : Prop
    extends Reading s t pc i k xs out where
  mask : gpr t 7 = escapeMask
  slot : gpr t 6 = unitSlot s

theorem QuoteAt.later (p : QuoteAt s t pc i k xs out) (q : CertCursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) : QuoteAt s u j i k xs out := by
  refine ⟨p.toFrame.later q bp sp,p.info,p.fit,p.limit,?_,?_,?_,?_,?_⟩
  all_goals rw [q.mem]
  · exact p.source
  · exact p.here
  · exact p.last
  · exact p.offset
  · exact p.bytes

theorem Reading.later (p : Reading s t pc i k xs out) (q : CertCursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4)
    (cur : gpr u 3 = gpr t 3) (dst : gpr u 13 = gpr t 13) (zero : gpr u 12 = gpr t 12) :
    Reading s u j i k xs out :=
  ⟨p.toQuoteAt.later q bp sp,cur.trans p.cur,dst.trans p.dst,zero.trans p.zero⟩

theorem Scanning.later (p : Scanning s t pc i k xs out) (q : CertCursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4)
    (cur : gpr u 3 = gpr t 3) (dst : gpr u 13 = gpr t 13) (zero : gpr u 12 = gpr t 12)
    (mask : gpr u 7 = gpr t 7) (slot : gpr u 6 = gpr t 6) : Scanning s u j i k xs out :=
  ⟨p.toReading.later q bp sp cur dst zero,mask.trans p.mask,slot.trans p.slot⟩

theorem QuoteAt.forget (p : QuoteAt s t pc i k xs out) : Decode.QuoteAt s t pc i k xs out :=
  ⟨p.toFrame.toCallee,p.info,p.fit,p.limit,p.source,p.here,p.last,p.offset,p.bytes⟩

theorem QuoteAt.lift (p : Decode.QuoteAt s t pc i k xs out)
    (safe : SafeReturn (stackTop s)) (cert : CertWalk s t) : QuoteAt s t pc i k xs out :=
  ⟨⟨p.toCallee,safe,cert⟩,p.info,p.fit,p.limit,p.source,p.here,p.last,p.offset,p.bytes⟩

theorem QuoteAt.outputArea (p : QuoteAt s t pc i k xs out) (space : i+1+out.length < k) :
    Area (emitAt i out) 1 := p.forget.outputArea space

section
variable [Separate σ]

theorem QuoteAt.byte (p : QuoteAt s t pc i k (b::xs) out) :
    DataReadable t (rawAt k) 1 ∧ memLoad t.external (rawAt k) 8 = b.toBitVec :=
  p.forget.byte

theorem QuoteAt.consume (p : QuoteAt s t pc i k (b::xs) out)
    (w : Checked.PutBlock t u j (gpr s 7+8) (rawAt (k+1))) :
    QuoteAt s u j i (k+1) xs out ∧
      DataReadable u (rawAt k) 1 ∧ memLoad u.external (rawAt k) 8 = b.toBitVec := by
  obtain ⟨q,rd,val⟩ := p.forget.consume w.toPutBlock
  exact ⟨QuoteAt.lift q p.safe (p.cert.join (.one w.cert)),rd,val⟩

theorem QuoteAt.emit (p : QuoteAt s t pc i k xs out) (space : i+1+out.length < k)
    (w : Checked.PutBlock t u j (emitAt i out) b.toBitVec) : QuoteAt s u j i k xs (out ++ [b]) :=
  QuoteAt.lift (p.forget.emit space w.toPutBlock) p.safe (p.cert.join (.one w.cert))

theorem QuoteAt.localWord {value : BitVec 32} (p : QuoteAt s t pc i k xs out)
    (w : Checked.PutBlock t u j (unitSlot s) value) :
    QuoteAt s u j i k xs out ∧ memLoad u.external (unitSlot s) 32 = value := by
  obtain ⟨q,val⟩ := p.forget.localWord w.toPutBlock
  exact ⟨QuoteAt.lift q p.safe (p.cert.join (.one w.cert)),val⟩

end

section
variable [Separate σ] [StackModel σ]

theorem quoteReturn (p : Frame s t 0x4374 P)
    (off : ∀ j, (stackPtr s).toNat ≤ j+48 → j < (stackPtr s).toNat+8 → ¬ P j)
    (result : dword t 12 = BitVec.ofNat 32 n) (small : n < 2^32) :
    ∃ u, Back s u t.external (BitVec.ofNat 64 n) ∧
      Changed s.external u.external (fun j => Spills s 9 j ∨ P j) ∧ CertWalk s u := by
  obtain ⟨a,ha,ga⟩ := x4374 (CertCursor.start (p.site quotedFound))
  obtain ⟨b,hb,gb⟩ := x4377 ha
  have endState : Exiting quotedCode s b 0x437b 6 t.external (BitVec.ofNat 64 n) := by
    refine ⟨⟨hb.toSite,p.path.join hb.path,hb.mem,?_,by intros; omega,?_⟩,p.cert.join hb.cert⟩
    · change gpr b 4 = _
      rw [gb,ga]
      change stackPtr t + 8 = _
      rw [p.sp,slotSP,BitVec.sub_add_cancel]
    · rw [gb,ga,result]; exact u32_widen small
  obtain ⟨u,r,cert⟩ := quotedRestore (p.layout off) endState p.safe
  exact ⟨u,r,r.mem.symm ▸ p.total,cert⟩

theorem quoteNo (p : Frame s t 0x4374 (QuoteWrites s i k)) (info : QuoteArgs s)
    (zero : gpr t 12 = 0) (le : i ≤ k) (endBound : k ≤ n) (bound : k ≤ 4194304) :
    HighQuoteExit s i n none := by
  obtain ⟨u,r,d,cert⟩ := quoteReturn (n := 0) p (info.off bound)
    (by rw [dword,zero]; rfl) (by decide)
  exact ⟨u,k,le,endBound,by rw [r.mem]; exact r,d,cert,fun _ _ h => nomatch h⟩

theorem Reading.reject (p : Reading s t 0x4374 i k xs out) (bound : k ≤ n) :
    HighQuoteExit s i n none := by
  have := p.limit
  have := p.fit
  exact quoteNo p.toFrame p.info p.zero (by omega) bound (by omega)

theorem quoteClose (p : Reading s t 0x4369 i k xs out) (space : i+1+out.length < k) :
    HighQuoteExit s i (k+xs.length) (some (out,ws xs)) := by
  have ea : gpr t 13 + 0 = emitAt i out := by rw [p.dst]; exact BitVec.add_zero _
  obtain ⟨a,wa⟩ := x4369 (p.site quotedFound) (by rw [ea]; exact p.loaded.write (p.outputArea space))
  rw [ea] at wa
  have pa := p.emit (b := 0) space wa
  obtain ⟨b,hb,gb⟩ := x436e (CertCursor.start (pa.site quotedFound))
  have pb := pa.later hb (by rw [gb]; rfl) (by rw [gb]; rfl)
  have := p.limit
  obtain ⟨u,r,d,cert⟩ := quoteReturn (n := 1) pb.toFrame (p.info.off (by omega))
    (by rw [dword,gb]; rfl) (by decide)
  refine ⟨u,k,by omega,by omega,by rw [r.mem]; exact r,d,cert,?_⟩
  intro bs rest ok
  cases ok
  rw [r.mem]
  exact ⟨space,pb.offset,pb.bytes,pb.here,xs,rfl,pb.source,rfl⟩

end

section
structure QuoteLoop (s t : X86.State σ) (i k : Nat) (xs out : Bytes) : Prop
    extends Scanning s t 0x4105 i k xs out where
  addr : gpr t 0 = rawAt k
  stopAt : gpr t 1 = rawAt (k + xs.length)
  more : xs ≠ []

inductive QuoteNext (s : X86.State σ) (i k : Nat) (xs out : Bytes) : Prop where
  | loop {t : X86.State σ} (p : QuoteLoop s t i k xs out)
  | endInput (done : HighQuoteExit s i k none) (empty : xs = [])

variable [Separate σ] [StackModel σ]

theorem quoteResume (p : Scanning s t 0x4353 i k xs out) :
    QuoteNext s i k xs out := by
  obtain ⟨a,ha,ga⟩ := x4353 (CertCursor.start (p.site quotedFound)) (by rw [p.cur]; exact p.loaded.read p.info.posArea)
  rw [p.cur,p.here] at ga
  have cur : gpr a 3 = gpr s 7 := by rw [ga]; exact p.cur
  have live : Loaded a.external := ha.mem.symm ▸ p.loaded
  obtain ⟨b,hb,gb⟩ := x4357 ha (by rw [cur]; exact live.read p.info.endArea)
  rw [cur,ha.mem,p.last] at gb
  obtain ⟨c,hc,gc,fc⟩ := x435b hb
  have addr : gpr b 0 = rawAt k := by rw [gb,ga]; rfl
  have last : gpr b 1 = rawAt (k+xs.length) := by rw [gb]; rfl
  obtain ⟨d,hd,gd⟩ := x435e hc
  have := p.limit
  rw [fc,addr,last,rawAt_nat (by omega),rawAt_nat (by omega)] at hd
  have pd := p.later hd (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
    (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
    (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  by_cases empty : xs = []
  · rw [decide_eq_false (by rw [empty,List.length_nil]; omega)] at pd
    obtain ⟨e,he,ge⟩ := x4364 (CertCursor.start (pd.site quotedFound))
    obtain ⟨f,hf,gf⟩ := x4367 he
    rw [BitVec.xor_self] at ge
    have pf := pd.toQuoteAt.later hf (by rw [gf,ge]; rfl) (by rw [gf,ge]; rfl)
    exact QuoteNext.endInput (quoteNo pf.toFrame p.info (by rw [gf,ge]; rfl)
      (by have := p.fit; omega) (by omega) (by omega)) empty
  · rw [decide_eq_true (by have := List.length_pos_iff.mpr empty; omega)] at pd
    exact .loop (t := d) ⟨pd,by rw [gd,gc,addr],by rw [gd,gc,last],empty⟩

theorem quoteByte (p : Scanning s t 0x434c i k xs out)
    (space : i+1+out.length < k) (byte : octet t 14 = b.toBitVec) :
    QuoteNext s i k xs (out ++ [b]) := by
  have ea : gpr t 13 + 0 = emitAt i out := by rw [p.dst]; exact BitVec.add_zero _
  obtain ⟨a,wa⟩ := x434c (p.site quotedFound) (by rw [ea]; exact p.loaded.write (p.outputArea space))
  rw [ea,byte] at wa
  have pa := p.emit space wa
  obtain ⟨c,hc,gc⟩ := x4350 (CertCursor.start (pa.site quotedFound))
  have pc := pa.later hc (by rw [gc]; rfl) (by rw [gc]; rfl)
  exact quoteResume (t := c) ⟨⟨pc,by rw [gc,wa.regs]; exact p.cur,
    by rw [gc,wa.regs,emitAt_next,← p.dst]; rfl,by rw [gc,wa.regs]; exact p.zero⟩,
    by rw [gc,wa.regs]; exact p.mask,by rw [gc,wa.regs]; exact p.slot⟩

end

section
structure Slash (s t : X86.State σ) (i k : Nat) (xs out : Bytes) : Prop
    extends Scanning s t 0x412f i (k+1) xs out where
  stale : gpr t 0 = rawAt k
  addr : gpr t 2 = rawAt (k+1)
  endPtr : gpr t 1 = rawAt (k+1+xs.length)

variable [Separate σ] [StackModel σ]

theorem quoteRead (p : QuoteLoop s t i k (b::xs) out) :
    if b = 34 then HighQuoteExit s i (k+1+xs.length) (some (out,ws xs))
    else if b < 32 then HighQuoteExit s i (k+1+xs.length) none
    else if b = 92 then ∃ u, Slash s u i k xs out
    else QuoteNext s i (k+1) xs (out ++ [b]) := by
  obtain ⟨a,ha,ga⟩ := x4105 (CertCursor.start (p.site quotedFound))
  have pa := p.toScanning.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
    (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
    (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨c,w⟩ := x4109 (pa.site quotedFound)
    (by rw [pa.cur]; exact pa.loaded.write p.info.posArea)
  have ptr : gpr a 2 = rawAt (k+1) := by rw [ga,rawAt_next,← p.addr]; rfl
  rw [pa.cur,ptr] at w
  obtain ⟨pc,rd,byte⟩ := pa.consume w
  have sc : Scanning s c 0x410d i (k+1) xs out :=
    ⟨⟨pc,by rw [w.regs]; exact pa.cur,by rw [w.regs]; exact pa.dst,by rw [w.regs]; exact pa.zero⟩,
      by rw [w.regs]; exact pa.mask,by rw [w.regs]; exact pa.slot⟩
  have addr : gpr c 0 = rawAt k := by rw [w.regs,ga]; exact p.addr
  have ea : gpr c 0 + 0 = rawAt k := by rw [addr]; exact BitVec.add_zero _
  obtain ⟨d,hd,gd⟩ := x410d (CertCursor.start (pc.site quotedFound)) (ea.symm ▸ rd)
  rw [ea,byte,ext_eq] at gd
  obtain ⟨e,he,ge,fe⟩ := x4111 hd
  obtain ⟨f,hf,gf⟩ := x4115 he
  have val : gpr d 14 = extByte b := by rw [gd]; rfl
  rw [fe,dword,val,show (0x22 : BitVec 32) = (34 : UInt8).toBitVec.setWidth 32 from rfl,eqExt] at hf
  have pf := sc.later hf (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
    (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
    (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
  split
  · next eq =>
    rw [decide_eq_true eq] at pf
    exact quoteClose pf.toReading (by have := p.fit; omega)
  · next ne =>
    rw [decide_eq_false ne] at pf
    obtain ⟨g,hg,gg,fg⟩ := x411b (CertCursor.start (pf.site quotedFound))
    obtain ⟨h,hh,gh⟩ := x411f hg
    rw [fg,octet,gf,ge,val,ext_low] at hh
    change CertCursor quotedCode f h (if decide (b < 32) then 0x4374 else 0x4125) at hh
    have ph := pf.later hh (by rw [gh,gg]) (by rw [gh,gg])
      (by rw [gh,gg]) (by rw [gh,gg]) (by rw [gh,gg])
      (by rw [gh,gg]) (by rw [gh,gg])
    split
    · next lt =>
      rw [decide_eq_true lt] at ph
      exact ph.reject (by omega)
    · next high =>
      rw [decide_eq_false high] at ph
      obtain ⟨r,hr,gr,fr⟩ := x4125 (CertCursor.start (ph.site quotedFound))
      obtain ⟨v,hv,gv⟩ := x4129 hr
      rw [fr,dword,gh,gg,gf,ge,val,show (0x5c : BitVec 32) = (92 : UInt8).toBitVec.setWidth 32 from rfl,eqExt] at hv
      have pv := ph.later hv (by rw [gv,gr]) (by rw [gv,gr])
        (by rw [gv,gr]) (by rw [gv,gr]) (by rw [gv,gr])
        (by rw [gv,gr]) (by rw [gv,gr])
      split
      · next slash =>
        rw [decide_eq_true slash] at pv
        refine ⟨v,pv,?_,?_,?_⟩
        · rw [gv,gr,gh,gg,gf,ge,gd]; exact addr
        · rw [gv,gr,gh,gg,gf,ge,gd,w.regs]; exact ptr
        · rw [gv,gr,gh,gg,gf,ge,gd,w.regs,ga]
          have q := p.stopAt
          rw [List.length_cons,show k+(xs.length+1) = k+1+xs.length by omega] at q
          exact q
      · next normal =>
        rw [decide_eq_false normal] at pv
        exact quoteByte pv (by have := p.fit; omega)
          (by rw [octet,gv,gr,gh,gg,gf,ge,val,ext_low])

end

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Quote
