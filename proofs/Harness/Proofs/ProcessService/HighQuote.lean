import Harness.Proofs.ProcessService.HighQuoteUnicode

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

section
variable [Separate σ] [StackModel σ]

theorem QuoteNext.run (p : QuoteNext s i k xs out) (enough : xs.length ≤ fuel) :
    HighQuoteExit s i (k+xs.length) (stringLoop fuel xs out).result := by
  induction fuel generalizing xs out k with
  | zero =>
    cases p with
    | loop h => exact False.elim (h.more (List.length_eq_zero_iff.mp (by omega)))
    | endInput done empty => subst xs; exact done
  | succ fuel ih =>
    cases p with
    | endInput done empty => subst xs; exact done
    | loop h =>
      cases xs with
      | nil => exact False.elim (h.more rfl)
      | cons b tail =>
        have read := quoteRead h
        rw [List.length_cons] at enough
        rw [List.length_cons,show k+(tail.length+1) = k+1+tail.length by omega]
        by_cases close : b = 34
        · subst b
          rw [ite_eq_left rfl] at read
          simpa only [stringLoop,ToolsArgs.StringRun.result,ite_true,ToolsArgs.space_eq] using read
        rw [ite_eq_right close] at read
        by_cases slash : b = 92
        · subst b
          rw [ite_eq_right (by decide),ite_eq_left rfl] at read
          obtain ⟨u,pu⟩ := read
          have step := escapeRun pu h.fit
          rw [stringLoop]
          cases eq : ToolsArgs.escape tail with
          | none =>
            rw [eq] at step
            exact step
          | some chunk =>
            rcases chunk with ⟨bs,rest⟩
            rw [eq,AfterEscape] at step
            have := (ToolsArgs.escape_safe eq).2
            have r := ih step (by omega)
            rw [Nat.sub_add_cancel (by omega)] at r
            exact r
        simp only [stringLoop]
        split
        · next bad =>
          rw [ite_eq_left bad] at read
          exact read
        · next good =>
          rw [ite_eq_right good,ite_eq_right slash] at read
          exact ih read (by omega)

theorem quoteTail (p : QuoteNext s i (i+1) xs []) (enough : xs.length ≤ fuel) :
    HighQuoteExit s i (i+1+xs.length) (quotedTail fuel xs []) := by
  rw [← ToolsArgs.stringLoop_eq]
  exact p.run enough

end

section
structure Opening (s t : X86.State σ) (pc i : Nat) (xs : Bytes) : Prop
    extends Frame s t pc Nowhere where
  input : QuoteInput s i xs
  cur : gpr t 7 = gpr s 7
  dest : gpr t 6 = gpr s 6
  zero : gpr t 12 = 0
  addr : gpr t 0 = rawAt i
  last : gpr t 1 = rawAt (i+xs.length)

variable [Separate σ] [StackModel σ]

theorem quotePrime (p : QuoteAt s t 0x40df i (i+1) xs [])
    (cur : gpr t 3 = gpr s 7) (zero : gpr t 12 = 0)
    (addr : gpr t 0 = rawAt (i+1)) (last : gpr t 1 = rawAt (i+1+xs.length))
    (offset : dword t 2 = BitVec.ofNat 32 (i+1)) : QuoteNext s i (i+1) xs [] := by
  obtain ⟨a,ha,ga,fa⟩ := x40df (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc⟩ := x40e2 ha
  have := p.limit
  rw [fa,addr,last,rawAt_nat (by omega),rawAt_nat (by omega)] at hc
  have pc := p.later hc (by rw [gc,ga]) (by rw [gc,ga])
  by_cases empty : xs = []
  · rw [decide_eq_false (by rw [empty,List.length_nil]; omega)] at pc
    exact .endInput (quoteNo pc.toFrame p.info (by rw [gc,ga,zero]) (by omega)
      (by omega) (by omega)) empty
  rw [decide_eq_true (by have := List.length_pos_iff.mpr empty; omega)] at pc
  obtain ⟨d,hd,gd⟩ := x40e8 (CertCursor.start (pc.site quotedFound))
  rw [show dword c 2 = BitVec.ofNat 32 (i+1) by rw [dword,gc,ga]; exact offset,u32_widen (by omega)] at gd
  obtain ⟨e,he,ge⟩ := x40ea hd
  obtain ⟨f,hf,gf⟩ := x40f1 he
  obtain ⟨g,hg,gg⟩ := x40f4 hf
  obtain ⟨r,hr,gr⟩ := x40fe hg
  obtain ⟨u,hu,gu⟩ := x4102 hr
  rw [BitVec.xor_self] at gu
  have pu := pc.later hu (by rw [gu,gr,gg,gf,ge,gd]; rfl) (by rw [gu,gr,gg,gf,ge,gd]; rfl)
  refine .loop (t := u) ⟨⟨⟨pu,?_,?_,?_⟩,?_,?_⟩,?_,?_,empty⟩
  · rw [gu,gr,gg,gf,ge,gd,gc,ga]; exact cur
  · rw [gu,gr,gg,gf,ge,gd,emitAt,List.length_nil,bump_zero]; rfl
  · rw [gu]; rfl
  · rw [gu,gr,gg]; rfl
  · have bp : gpr g 5 = slotSP s 1 := by rw [gg,gf,ge,gd]; exact pc.bp
    rw [gu,gr,bp]; rfl
  · rw [gu,gr,gg,gf,ge,gd,gc,ga]; exact addr
  · rw [gu,gr,gg,gf,ge,gd,gc,ga]; exact last

end

section
variable [Separate σ] [StackModel σ]

theorem quoteOpen (p : Opening s t 0x40cd i (34::xs)) : QuoteNext s i (i+1) xs [] := by
  have info := p.input.toQuoteArgs
  have := info.cur
  have := info.hi
  have := info.pos
  have := info.endPos
  have := info.offset
  have := info.room.1
  have bound := p.input.bound
  rw [List.length_cons] at bound
  have := rawAt_nat (i := i+1) (by omega)
  obtain ⟨a,ha,ga⟩ := x40cd (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc⟩ := x40d0 ha
  have pc := p.toFrame.later hc (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl)
  have wide : Frame s c 0x40d3 (QuoteWrites s i (i+1)) :=
    pc.widen (by simp [Nowhere])
  have cur : gpr c 7 = gpr s 7 := by rw [gc,ga]; exact p.cur
  have ptr : gpr c 0 = rawAt (i+1) := by rw [gc,ga,rawAt_next,← p.addr]; rfl
  obtain ⟨d,w⟩ := x40d3 (pc.site quotedFound) (by rw [cur]; exact pc.loaded.write info.posArea)
  rw [cur,ptr] at w
  obtain ⟨pd,_,pos⟩ := wide.store w info.posArea (fun _ h => .inr (.inl h)) (by decide) (by decide)
  obtain ⟨e,he,ge⟩ := x40d7 (CertCursor.start (pd.site quotedFound))
  have ea : gpr e 7 + 0 = gpr s 7 := by rw [ge,w.regs]; exact (BitVec.add_zero _).trans cur
  have live : Loaded e.external := he.mem.symm ▸ pd.loaded
  obtain ⟨f,hf,gf⟩ := x40da he (by rw [ea]; exact live.read (.inr (.inl (by omega))))
  have base : memLoad e.external (gpr e 7 + 0) 64 = rawBase := by
    rw [ea,he.mem,pd.total.load _ _ (by omega) (by unfold Spills QuoteWrites SpanAt; intros; omega),p.input.base]
  have src : gpr e 2 = rawAt (i+1) := by rw [ge,w.regs]; exact ptr
  rw [base,src,rawAt,bump,BitVec.add_comm rawBase,BitVec.add_sub_cancel] at gf
  have pf := pd.later hf (by rw [gf,ge]; rfl) (by rw [gf,ge]; rfl)
  have val : dword f 2 = BitVec.ofNat 32 (i+1) := by rw [dword,gf]; exact u32_narrow
  have dest : gpr f 6 + 0 = gpr s 6 := by
    rw [gf,ge,w.regs,gc,ga]
    change gpr t 6 + 0#64 = _
    rw [BitVec.add_zero,p.dest]
  have whereAt : Area (gpr s 6) 4 := by unfold Area; omega
  obtain ⟨g,wg⟩ := x40dd (pf.site quotedFound) (by rw [dest]; exact pf.loaded.write whereAt)
  rw [dest,val] at wg
  obtain ⟨pg,delta,offset⟩ := pf.store wg whereAt
    (fun _ h => .inr (.inr (.inl h))) (by decide) (by decide)
  have after : QuoteAt s g 0x40df i (i+1) xs [] := by
    refine ⟨pg,info,by simp,by omega,?_,?_,?_,offset,.nil⟩
    · have tail : Resident s.external (rawAt (i+1)) xs := by
        rw [rawAt,bump_add]
        exact Resident.tail (d := [34]) p.input.raw
      exact pg.total.bytes tail (by omega) (by unfold Spills QuoteWrites SpanAt; intros; omega)
    · rw [delta.load _ _ (by omega) (by unfold SpanAt; intros; omega),hf.mem,pos]
    · rw [pg.total.load _ _ (by omega) (by unfold Spills QuoteWrites SpanAt; intros; omega),
        p.input.last,List.length_cons,show i+(xs.length+1) = i+1+xs.length by omega]
  refine quotePrime after ?_ ?_ ?_ ?_ (by rw [dword,wg.regs]; exact val)
  · rw [wg.regs,gf,ge,w.regs,gc,ga]; exact p.cur
  · rw [wg.regs,gf,ge,w.regs,gc,ga]; exact p.zero
  · rw [wg.regs,gf,ge,w.regs]; exact ptr
  · rw [wg.regs,gf,ge,w.regs,gc,ga]
    have h := p.last
    rw [List.length_cons,show i+(xs.length+1) = i+1+xs.length by omega] at h
    exact h

end

section
variable [Separate σ] [StackModel σ]

theorem openTest (p : Opening s t 0x40c4 i (b::xs)) (enough : xs.length ≤ fuel) :
    HighQuoteExit s i (i+(b::xs).length) (quoteResult fuel (b::xs)) := by
  have lim := p.input.bound
  rw [List.length_cons] at lim
  have := p.args.room.1
  have := rawAt_nat (i := i) (by omega)
  have raw := p.total.bytes p.input.raw (by rw [List.length_cons]; omega)
    (by simp only [Spills,Nowhere,or_false,List.length_cons]; intros; omega)
  have byte := resident8 raw 0 (by simp)
  rw [bump_zero,List.getElem_cons_zero] at byte
  have ea : gpr t 0 + 0 = rawAt i := by rw [p.addr]; exact BitVec.add_zero _
  obtain ⟨a,ha,ga,fa⟩ := x40c4 (CertCursor.start (p.site quotedFound))
    (by rw [ea]; exact p.loaded.read (.inl (by omega)))
  obtain ⟨c,hc,gc⟩ := x40c7 ha
  rw [fa,ea,byte] at hc
  have pc := p.toFrame.later hc (by rw [gc,ga]) (by rw [gc,ga])
  rw [quoteResult]
  split
  · next eq =>
    subst b
    have op : Opening s c 0x40cd i (34::xs) :=
      ⟨pc,p.input,by rw [gc,ga,p.cur],by rw [gc,ga,p.dest],by rw [gc,ga,p.zero],
        by rw [gc,ga,p.addr],by rw [gc,ga,p.last]⟩
    rw [List.length_cons,show i+(xs.length+1) = i+1+xs.length by omega]
    exact quoteTail (quoteOpen op) enough
  · next ne =>
    have dif : b.toBitVec ≠ 0x22 := fun eq => ne (UInt8.toBitVec_inj.mp eq)
    rw [beq_eq_false_iff_ne.mpr dif] at pc
    exact quoteNo (k := i) (pc.widen (by simp [Nowhere])) p.input.toQuoteArgs
      (by rw [gc,ga,p.zero]) (by omega) (by omega) (by omega)

theorem quoted_run (site : Binary.Site quotedCode s 0x40a2) (input : QuoteInput s i xs)
    (enough : xs.length ≤ fuel+1) (safe : SafeReturn (stackTop s)) :
    HighQuoteExit s i (i+xs.length) (quoteResult fuel xs) := by
  obtain ⟨a,pa,bp⟩ := quotedSave (savedLayout input.room input.loaded input.target quotedFound) site
  have cur : Loaded a.external := pa.mem.symm ▸ (changeSaved input.room 6 (by decide)).live input.loaded
  have ptr : pushAddr a = slotSP s 7 := by rw [pushAddr,pa.sp]; rfl
  have atPtr : (pushAddr a).toNat = (stackPtr s).toNat - 56 := by
    rw [ptr,input.room.sp 7 (by decide)]
  obtain ⟨lo,hi⟩ := input.room
  obtain ⟨b,w,edge⟩ := x40af pa.toSite (cur.write (.inr (.inl (by omega))))
  have pb := Frame.enter input.toCalleeArgs pa bp w safe edge
  have arg : gpr b 7 = gpr s 7 := (w.keep 7 (by decide)).trans (pa.keep 7 (by decide) (by decide))
  have dst : gpr b 6 = gpr s 6 := (w.keep 6 (by decide)).trans (pa.keep 6 (by decide) (by decide))
  have := input.pos
  have := input.endPos
  have := input.cur
  have := input.hi
  obtain ⟨c,hc,gc⟩ := x40b0 (CertCursor.start (pb.site quotedFound))
    (by rw [arg]; exact pb.loaded.read input.posArea)
  rw [arg,pb.total.load _ _ (by omega) (by simp only [Spills,Nowhere,or_false]; intros; omega),input.here] at gc
  have carg : gpr c 7 = gpr s 7 := by rw [gc]; exact arg
  have live : Loaded c.external := hc.mem.symm ▸ pb.loaded
  obtain ⟨d,hd,gd⟩ := x40b4 hc (by rw [carg]; exact live.read input.endArea)
  rw [carg,hc.mem,pb.total.load _ _ (by omega) (by simp only [Spills,Nowhere,or_false]; intros; omega),input.last] at gd
  obtain ⟨e,he,ge⟩ := x40b8 hd
  rw [BitVec.xor_self] at ge
  obtain ⟨f,hf,gf,ff⟩ := x40bb he
  obtain ⟨g,hg,gg⟩ := x40be hf
  have addr : gpr e 0 = rawAt i := by rw [ge,gd,gc]; rfl
  have last : gpr e 1 = rawAt (i+xs.length) := by rw [ge,gd]; rfl
  rw [ff,addr,last,rawAt_eq input.bound] at hg
  have pg := pb.later hg (by rw [gg,gf,ge,gd,gc]; rfl) (by rw [gg,gf,ge,gd,gc]; rfl)
  have zero : gpr g 12 = 0 := by rw [gg,gf,ge]; rfl
  have lim := input.bound
  cases xs with
  | nil =>
    exact quoteNo (k := i) (pg.widen (by simp [Nowhere])) input.toQuoteArgs zero
      (by omega) (by omega) (by omega)
  | cons z tail =>
    rw [List.length_cons] at enough
    exact openTest (t := g) ⟨pg,input,by rw [gg,gf,ge,gd,gc]; exact arg,
      by rw [gg,gf,ge,gd,gc]; exact dst,zero,by rw [gg,gf,addr],by rw [gg,gf,last]⟩ (by omega)

end

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Quote

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

theorem highQuote : HighQuote := by
  intro σ _ _ _ _ _ _ _ _ s i xs fuel site input enough safe
  exact Checked.Quote.quoted_run site input enough safe

end JobChannel.HTTPS.Agent.ServiceElf.Decode
