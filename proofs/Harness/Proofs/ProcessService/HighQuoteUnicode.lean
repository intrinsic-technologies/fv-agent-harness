import Harness.Proofs.ProcessService.HighQuoteHex
import Harness.Proofs.ProcessService.HighQuoteDispatch
import Harness.Proofs.ProcessService.HighQuoteEncode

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
theorem Reading.afterHex (p : Reading s t pc i k xs out)
    (q : Frame s u j (QuoteWrites s i (k+consumedHex xs)))
    (d : Changed t.external u.external (EscapeWrites s))
    (pos : memLoad u.external (gpr s 7+8) 64 = rawAt (k+consumedHex xs))
    (saved : ∀ r ∈ preserved, gpr u r = gpr t r) :
    Reading s u j i (k+consumedHex xs) (hex4 xs).rest out := by
  have := p.limit
  have := p.fit
  have := p.info.room.1
  have := p.info.pos
  have := p.info.cur
  have := p.info.hi
  have := p.info.offset
  have := p.info.endPos
  have := tokenAt_nat (i := i) (by omega)
  have := rawAt_nat (i := k) (by omega)
  obtain ⟨len,suffix⟩ := ToolsArgs.hex4_suffix xs
  have le : consumedHex xs ≤ xs.length := by unfold consumedHex; omega
  have sum : k+consumedHex xs+(hex4 xs).rest.length = k+xs.length := by unfold consumedHex; omega
  refine ⟨⟨q,p.info,by omega,by omega,?_,pos,?_,?_,?_⟩,(saved 3 (by decide)).trans p.cur,
    (saved 13 (by decide)).trans p.dst,(saved 12 (by decide)).trans p.zero⟩
  · have src := d.bytes p.source (by omega) (by unfold EscapeWrites SpanAt; intros; omega)
    have eq : xs.take (consumedHex xs) ++ (hex4 xs).rest = xs := by
      exact (congrArg (fun ys => xs.take (consumedHex xs) ++ ys) suffix).symm.trans (List.take_append_drop ..)
    have parts : Resident u.external (rawAt k) (xs.take (consumedHex xs) ++ (hex4 xs).rest) :=
      eq.symm ▸ src
    have tail := parts.tail
    rw [List.length_take,Nat.min_eq_left le,rawAt,← bump_add] at tail
    exact tail
  · rw [d.load _ _ (by omega) (by unfold EscapeWrites SpanAt; intros; omega),p.last,sum]
  · rw [field32,d.load _ _ (by omega) (by unfold EscapeWrites SpanAt; intros; omega)]
    exact p.offset
  · exact d.bytes p.bytes (by omega) (by unfold EscapeWrites SpanAt; intros; omega)

variable [Separate σ] [StackModel σ]

theorem Reading.hex (p : Reading s t pc i k xs out)
    (w : Pushed t u 0x4386 (pcAt j)) (edge : CertStep t u)
    (safe : SafeReturn (pcAt j)) (target : (pcAt j).toNat < memoryLimit σ)
    (arg : gpr t 7 = gpr s 7) (slot : gpr t 6 = unitSlot s ∨ gpr t 6 = lowSlot s) :
    ∃ v, Reading s v j i (k+consumedHex xs) (hex4 xs).rest out ∧
      dword v 0 = (if (codeUnit xs).isSome then 1 else 0) ∧
      (∀ n tail, codeUnit xs = some (n,tail) → memLoad v.external (gpr t 6) 32 = BitVec.ofNat 32 n) ∧
      ∀ r ∈ preserved, gpr v r = gpr t r := by
  have := p.limit
  have := p.info.unit
  have := p.info.low
  have := p.spNat
  have := p.info.pos
  have := p.info.endPos
  have := p.info.cur
  have := p.info.hi
  obtain ⟨lo,hi⟩ := p.info.room
  have raw := rawAt_nat (i := k) (by omega)
  have ep : (pushAddr t).toNat = (stackPtr t).toNat-8 := sub_nat (by change 8 ≤ _; omega)
  have sp := congrArg BitVec.toNat w.sp
  have src : gpr u 7 = gpr s 7 := (w.keep 7 (by decide)).trans arg
  have dst : gpr u 6 = gpr t 6 := w.keep 6 (by decide)
  have site : HexSite u := by
    refine ⟨by omega,?_,by rw [src]; omega,by rw [src]; omega⟩
    rw [dst]
    rcases slot with h|h <;> rw [h] <;> omega
  have init : Changed t.external u.external (SpanAt (pushAddr t) 8) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  have start : startPtr u = rawAt k := by
    rw [startPtr,src,init.load _ _ (by omega) (by unfold SpanAt; intros; omega),p.here]
  have last : memLoad u.external (gpr u 7+16) 64 = inputPtr u xs.length := by
    rw [inputPtr,start,src,init.load _ _ (by omega) (by unfold SpanAt; intros; omega),
      p.last,rawAt,rawAt,bump_add]; rfl
  have retaddr : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  obtain ⟨v,_,_,r,cert⟩ := highHex4 (xs := xs) (init.live p.loaded) w.ready w.rip site
    (by rw [start]; exact init.bytes p.source (by omega) (by unfold SpanAt; intros; omega))
    (by rw [start]; omega) (by rw [start]; omega) last (by rw [retaddr]; exact target)
    (by rw [retaddr]; exact safe)
  have saved : ∀ j ∈ preserved, gpr v j = gpr t j := by
    intro j hj
    have ne : j ≠ 4 := (show ∀ j ∈ preserved, j ≠ 4 by decide) _ hj
    exact (r.run.saved _ hj).trans (w.keep _ (by simpa using ne))
  have := site.dest
  have := site.push
  have d : Changed t.external v.external (EscapeWrites s) := by
    refine (init.widen (by unfold EscapeWrites SpanAt; intros; omega)).trans (r.writes.widen ?_)
    unfold HexArea EscapeWrites SpanAt
    rw [src]
    intros; omega
  have callee : Frame s v j (QuoteWrites s i (k+consumedHex xs)) := by
    refine ⟨⟨p.args,r.run.ready,r.run.rip.trans retaddr,p.wide,
      (p.path.join (walk_one w.step)).join r.run.path.path,
      (p.delta.widen ?_).trans (d.widen ?_), (saved 5 (by decide)).trans p.bp,?_⟩,
      p.safe,p.cert.join (.cons edge cert)⟩
    · unfold LocalSpan QuoteWrites SpanAt; intros; omega
    · unfold EscapeWrites LocalSpan QuoteWrites SpanAt; intros; omega
    · rw [r.run.sp,w.sp,pushAddr,BitVec.sub_add_cancel,p.sp]
  refine ⟨v,p.afterHex callee d ?_ saved,r.run.result,?_,saved⟩
  · have h := r.cursor
    rw [src,inputPtr,start] at h
    rw [rawAt,bump_add]; exact h
  · rw [← dst]; exact r.out

end

section
def UnicodeCase (s : X86.State σ) (i endPos : Nat) (out : Bytes) : Option (Nat × Bytes) → Prop
  | none => HighQuoteExit s i endPos none
  | some (n,tail) => QuoteNext s i (endPos-tail.length) tail (out ++ encodeScalar n)

structure HighAt (s t : X86.State σ) (pc i k : Nat) (xs out : Bytes) (n : Nat) : Prop
    extends Reading s t pc i k xs out where
  space : i+1+out.length+4 ≤ k
  high : 0xd800 ≤ n ∧ n ≤ 0xdbff
  unit : dword t 14 = BitVec.ofNat 32 n
  ptr : gpr t 15 = unitSlot s

theorem HighAt.later (p : HighAt s t pc i k xs out n) (q : CertCursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4)
    (cur : gpr u 3 = gpr t 3) (dst : gpr u 13 = gpr t 13) (zero : gpr u 12 = gpr t 12)
    (unit : gpr u 14 = gpr t 14) (ptr : gpr u 15 = gpr t 15) :
    HighAt s u j i k xs out n :=
  ⟨p.toReading.later q bp sp cur dst zero,p.space,p.high,by rw [dword,unit]; exact p.unit,ptr.trans p.ptr⟩

end

section
variable [Separate σ] [StackModel σ]

theorem combinePair (p : HighAt s t 0x42aa i k xs out n)
    (low : 0xdc00 ≤ l ∧ l ≤ 0xdfff) (val : dword t 0 = BitVec.ofNat 32 l) :
    QuoteNext s i k xs (out ++ encodeScalar (pairCode n l)) := by
  obtain ⟨a,ha,ga⟩ := x42aa (CertCursor.start (p.site quotedFound))
  obtain ⟨b,hb,gb⟩ := x42ae ha
  obtain ⟨c,hc,gc⟩ := x42b1 hb
  have code : dword c 14 = BitVec.ofNat 32 (pairCode n l) := by
    rw [dword,gc,dword,gb,dword,ga,p.unit,
      show dword a 0 = BitVec.ofNat 32 l by rw [dword,ga]; exact val]
    change ((((((BitVec.ofNat 32 n <<< 10).setWidth 64).setWidth 32 +
      BitVec.ofNat 32 l).setWidth 64).setWidth 32 + 0xfca02400).setWidth 64).setWidth 32 = _
    rw [ToolsArgs.narrow32,ToolsArgs.narrow32,ToolsArgs.narrow32,pairAdd p.high low]
  have pc := p.toReading.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  have dest : gpr c 5 + (-44#64) = unitSlot s := by rw [pc.bp]; rfl
  obtain ⟨d,w⟩ := x42b8 (pc.site quotedFound) (by rw [dest]; exact pc.loaded.write p.info.unitArea)
  rw [dest,code] at w
  obtain ⟨pd,stored⟩ := pc.localWord w
  obtain ⟨e,he,ge⟩ := x42bc (CertCursor.start (pd.site quotedFound))
  obtain ⟨f,hf,gf⟩ := x42bf he
  obtain ⟨g,hg,gg⟩ := x42c9 hf
  have pg := pd.later hg (by rw [gg,gf,ge]; rfl) (by rw [gg,gf,ge]; rfl)
  have := p.high
  have enc : Encoding s g 0x42ce i k xs out (pairCode n l) := by
    refine ⟨⟨⟨pg,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_,by unfold pairCode; omega⟩
    · rw [gg,gf,ge,w.regs]; exact pc.cur
    · rw [gg,gf,ge,w.regs]; exact pc.dst
    · rw [gg,gf,ge,w.regs]; exact pc.zero
    · rw [gg,gf]; rfl
    · rw [gg,gf,ge,w.regs,gc,gb,ga]; exact p.ptr
    · rw [dword,gg,gf,ge,w.regs]; exact code
    · rw [hg.mem,stored]
    · rw [dword,gg]; rfl
  apply encodeRun (t := g) _ p.space
  rw [ite_eq_right (by unfold pairCode; omega)]
  exact enc

end

section
variable [Separate σ] [StackModel σ]

theorem testLow (p : HighAt s t 0x4291 i k xs out n)
    (val : memLoad t.external (lowSlot s) 32 = BitVec.ofNat 32 l) (bound : l ≤ 0xffff) :
    UnicodeCase s i (k+xs.length) out
      (if 0xdc00 ≤ l ∧ l ≤ 0xdfff then some (pairCode n l,xs) else none) := by
  have ea : gpr t 5 + (-48#64) = lowSlot s := by rw [p.bp]; rfl
  have := p.info.low
  obtain ⟨lo,hi⟩ := p.args.room
  obtain ⟨a,ha,ga⟩ := x4291 (CertCursor.start (p.site quotedFound))
    (by rw [ea]; exact p.loaded.read (.inr (.inl (by omega))))
  rw [ea,val] at ga
  have eax : dword a 0 = BitVec.ofNat 32 l := by rw [dword,ga]; exact ToolsArgs.narrow32 _
  obtain ⟨c,hc,gc,fc⟩ := x4294 ha
  obtain ⟨d,hd,gd⟩ := x4299 hc
  rw [fc,eax,u32_nat (by omega),show (0xdc00 : BitVec 32).toNat = 0xdc00 from rfl] at hd
  have pd := p.later hd (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl)
    (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl)
    (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl)
  by_cases below : l < 0xdc00
  · rw [decide_eq_true below] at pd
    rw [ite_eq_right (by omega)]
    exact pd.reject (by omega)
  rw [decide_eq_false below] at pd
  obtain ⟨e,he,ge,fe⟩ := x429f (CertCursor.start (pd.site quotedFound))
  obtain ⟨f,hf,gf⟩ := x42a4 he
  have src : dword d 0 = BitVec.ofNat 32 l := by rw [dword,gd,gc]; exact eax
  rw [fe,src,u32_nat (by omega),show (0xe000 : BitVec 32).toNat = 0xe000 from rfl] at hf
  have pf := pd.later hf (by rw [gf,ge]) (by rw [gf,ge])
    (by rw [gf,ge]) (by rw [gf,ge]) (by rw [gf,ge])
    (by rw [gf,ge]) (by rw [gf,ge])
  split
  · next ok =>
    rw [decide_eq_true (by omega : l < 0xe000)] at pf
    rw [UnicodeCase,Nat.add_sub_cancel]
    exact combinePair pf ok (by rw [dword,gf,ge]; exact src)
  · next bad =>
    rw [decide_eq_false (by omega : ¬l < 0xe000)] at pf
    exact pf.reject (by omega)

theorem secondUnit (p : HighAt s t 0x427d i k xs out n) :
    UnicodeCase s i (k+xs.length) out (lowResult n xs) := by
  obtain ⟨a,ha,ga⟩ := x427d (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc⟩ := x4280 ha
  have pc := p.later hc (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl)
    (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl)
    (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl)
  obtain ⟨d,w,edge⟩ := x4284 (pc.site quotedFound) pc.pushRoom
  have dest : gpr c 6 = lowSlot s := by
    rw [gc,ga]
    change gpr t 5 + (-48#64) = _
    rw [p.bp]; rfl
  obtain ⟨e,pe,code,slot,saved⟩ := pc.hex w edge (by decide) (Nat.lt_of_lt_of_le (by decide) p.wide)
    (by rw [gc,ga]; exact p.cur) (.inr dest)
  obtain ⟨f,hf,gf,ff⟩ := x4289 (CertCursor.start (pe.site quotedFound))
  obtain ⟨g,hg,gg⟩ := x428b hf
  rw [ff,code,← ToolsArgs.hex4_eq] at hg
  have high : HighAt s e 0x4289 i (k+consumedHex xs) (hex4 xs).rest out n :=
    ⟨pe,by have := p.space; omega,p.high,by rw [dword,saved 14 (by decide)]; exact pc.unit,
      (saved 15 (by decide)).trans pc.ptr⟩
  have pg := high.later hg (by rw [gg,gf]) (by rw [gg,gf])
    (by rw [gg,gf]) (by rw [gg,gf]) (by rw [gg,gf])
    (by rw [gg,gf]) (by rw [gg,gf])
  have sum : k+xs.length = k+consumedHex xs+(hex4 xs).rest.length := by
    have := (ToolsArgs.hex4_suffix xs).1
    unfold consumedHex; omega
  unfold lowResult
  cases eq : (hex4 xs).written with
  | none =>
    have bad : (hex4 xs).result = none := by rw [HexResult.result,eq]; rfl
    rw [bad] at pg
    rw [bad]
    exact pg.reject (by omega)
  | some y =>
    have good : (hex4 xs).result = some (y,(hex4 xs).rest) := by rw [HexResult.result,eq]; rfl
    rw [good] at pg
    have written := slot y _ ((ToolsArgs.hex4_eq xs).symm.trans good)
    rw [dest] at written
    rw [good,sum]
    exact testLow pg (hg.mem.symm ▸ written) (ToolsArgs.hex4_spec good).2.1

end

section
variable [Separate σ]

theorem HighAt.consume (p : HighAt s t pc i k (b::xs) out n)
    (w : Checked.PutBlock t u j (gpr s 7+8) (rawAt (k+1))) :
    HighAt s u j i (k+1) xs out n := by
  exact ⟨⟨(p.toQuoteAt.consume w).1,by rw [w.regs]; exact p.cur,
    by rw [w.regs]; exact p.dst,by rw [w.regs]; exact p.zero⟩,
    by have := p.space; omega,p.high,by rw [dword,w.regs]; exact p.unit,
    by rw [w.regs]; exact p.ptr⟩

variable [StackModel σ]

theorem pairU (p : HighAt s t 0x4263 i (k+1) xs out n)
    (old : gpr t 0 = rawAt k) (cur : gpr t 2 = rawAt (k+1))
    (endPtr : gpr t 1 = rawAt (k+1+xs.length)) :
    UnicodeCase s i (k+1+xs.length) out (lowSuffix n xs) := by
  obtain ⟨a,ha,ga,fa⟩ := x4263 (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc⟩ := x4266 ha
  rw [fa,cur,endPtr,rawAt_eq p.limit] at hc
  have pc := p.later hc (by rw [gc,ga]) (by rw [gc,ga])
    (by rw [gc,ga]) (by rw [gc,ga]) (by rw [gc,ga])
    (by rw [gc,ga]) (by rw [gc,ga])
  cases xs with
  | nil => exact pc.reject (by omega)
  | cons b ys =>
    have ea : gpr c 2 + 0 = rawAt (k+1) := by rw [gc,ga,cur]; exact BitVec.add_zero _
    obtain ⟨d,hd,gd,fd⟩ := x426c (CertCursor.start (pc.site quotedFound)) (ea.symm ▸ pc.byte.1)
    obtain ⟨e,he,ge⟩ := x426f hd
    rw [fd,ea,pc.byte.2] at he
    have pe := pc.later he (by rw [ge,gd]) (by rw [ge,gd])
      (by rw [ge,gd]) (by rw [ge,gd]) (by rw [ge,gd])
      (by rw [ge,gd]) (by rw [ge,gd])
    rw [lowSuffix]
    split
    · next eq =>
      subst b
      obtain ⟨f,hf,gf⟩ := x4275 (CertCursor.start (pe.site quotedFound))
      have pf := pe.later hf (by rw [gf]; rfl) (by rw [gf]; rfl)
        (by rw [gf]; rfl) (by rw [gf]; rfl) (by rw [gf]; rfl)
        (by rw [gf]; rfl) (by rw [gf]; rfl)
      obtain ⟨g,w⟩ := x4279 (pf.site quotedFound)
        (by rw [pf.cur]; exact pf.loaded.write p.info.posArea)
      have ptr : gpr f 0 = rawAt (k+2) := by rw [gf,ge,gd,gc,ga,old,rawAt,rawAt,bump_add]; rfl
      rw [pf.cur,ptr] at w
      rw [List.length_cons,show k+1+(ys.length+1) = k+2+ys.length by omega]
      exact secondUnit (pf.consume w)
    · next ne =>
      have dif : b.toBitVec ≠ 0x75 := fun eq => ne (UInt8.toBitVec_inj.mp eq)
      rw [beq_eq_false_iff_ne.mpr dif] at pe
      exact pe.reject (by omega)

theorem pairStart (p : HighAt s t 0x4241 i k xs out n) :
    UnicodeCase s i (k+xs.length) out (pairSuffix n xs) := by
  obtain ⟨a,ha,ga⟩ := x4241 (CertCursor.start (p.site quotedFound)) (by rw [p.cur]; exact p.loaded.read p.info.posArea)
  rw [p.cur,p.here] at ga
  have cur : gpr a 3 = gpr s 7 := by rw [ga]; exact p.cur
  have live : Loaded a.external := ha.mem.symm ▸ p.loaded
  obtain ⟨c,hc,gc⟩ := x4245 ha (by rw [cur]; exact live.read p.info.endArea)
  rw [cur,ha.mem,p.last] at gc
  obtain ⟨d,hd,gd,fd⟩ := x4249 hc
  obtain ⟨e,he,ge⟩ := x424c hd
  have addr : gpr c 0 = rawAt k := by rw [gc,ga]; rfl
  have last : gpr c 1 = rawAt (k+xs.length) := by rw [gc]; rfl
  rw [fd,addr,last,rawAt_eq p.limit] at he
  have pe := p.later he (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
    (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
    (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
  cases xs with
  | nil => exact pe.reject (by omega)
  | cons b ys =>
    have ea : gpr e 0 + 0 = rawAt k := by rw [ge,gd,addr]; exact BitVec.add_zero _
    obtain ⟨f,hf,gf,ff⟩ := x4252 (CertCursor.start (pe.site quotedFound)) (ea.symm ▸ pe.byte.1)
    obtain ⟨g,hg,gg⟩ := x4255 hf
    rw [ff,ea,pe.byte.2] at hg
    have pg := pe.later hg (by rw [gg,gf]) (by rw [gg,gf])
      (by rw [gg,gf]) (by rw [gg,gf]) (by rw [gg,gf])
      (by rw [gg,gf]) (by rw [gg,gf])
    rw [pairSuffix]
    split
    · next eq =>
      subst b
      obtain ⟨r,hr,gr⟩ := x425b (CertCursor.start (pg.site quotedFound))
      have pr := pg.later hr (by rw [gr]; rfl) (by rw [gr]; rfl)
        (by rw [gr]; rfl) (by rw [gr]; rfl) (by rw [gr]; rfl)
        (by rw [gr]; rfl) (by rw [gr]; rfl)
      obtain ⟨u,w⟩ := x425f (pr.site quotedFound)
        (by rw [pr.cur]; exact pr.loaded.write p.info.posArea)
      have ptr : gpr r 2 = rawAt (k+1) := by rw [gr,gg,gf,ge,gd,addr,rawAt_next]; rfl
      rw [pr.cur,ptr] at w
      rw [List.length_cons,show k+(ys.length+1) = k+1+ys.length by omega]
      refine pairU (pr.consume w) (by rw [w.regs,gr,gg,gf,ge,gd]; exact addr) (by rw [w.regs,ptr]) ?_
      rw [List.length_cons,show k+(ys.length+1) = k+1+ys.length by omega] at last
      rw [w.regs,gr,gg,gf,ge,gd]; exact last
    · next ne =>
      have dif : b.toBitVec ≠ 0x5c := fun eq => ne (UInt8.toBitVec_inj.mp eq)
      rw [beq_eq_false_iff_ne.mpr dif] at pg
      exact pg.reject (by omega)

end

section
variable [Separate σ] [StackModel σ]

theorem normalUnit (p : Reading s t 0x41ae i k xs out)
    (space : i+1+out.length+4 ≤ k) (bound : n ≤ 0xffff)
    (value : dword t 14 = BitVec.ofNat 32 n) (ptr : gpr t 15 = unitSlot s)
    (stored : memLoad t.external (unitSlot s) 32 = BitVec.ofNat 32 n)
    (mask : dword t 0 = BitVec.ofNat 32 n &&& 0xfffffc00) :
    UnicodeCase s i (k+xs.length) out
      (if 0xdc00 ≤ n ∧ n ≤ 0xdfff then none else some (n,xs)) := by
  obtain ⟨a,ha,ga,fa⟩ := x41ae (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc,fc⟩ := x41b3 ha
  obtain ⟨d,hd,gd,fd⟩ := x41bd hc
  obtain ⟨e,he,ge⟩ := x41c2 hd
  rw [fd,fc,fa,mask,(ToolsArgs.surrogate_checks bound).2.1] at he
  have pe := p.later he (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
    (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
  split
  · next bad =>
    rw [decide_eq_true bad] at pe
    exact pe.reject (by omega)
  · next good =>
    rw [decide_eq_false good] at pe
    obtain ⟨f,hf,gf⟩ := x41c8 (CertCursor.start (pe.site quotedFound))
    obtain ⟨g,hg,gg,fg⟩ := x41cb hf
    obtain ⟨r,hr,gr⟩ := x41d2 hg
    have src : dword f 14 = BitVec.ofNat 32 n := by rw [dword,gf,ge,gd,gc,ga]; exact value
    have small : n < 65536 := by omega
    rw [fg,src,u32_nat (by omega),show (0x10000 : BitVec 32).toNat = 65536 from rfl,decide_eq_true small] at hr
    obtain ⟨u,hu,gu⟩ := x41d8 hr
    have pu := pe.later hu (by rw [gu,gr,gg,gf]; rfl) (by rw [gu,gr,gg,gf]; rfl)
      (by rw [gu,gr,gg,gf]; rfl) (by rw [gu,gr,gg,gf]; rfl) (by rw [gu,gr,gg,gf]; rfl)
    rw [UnicodeCase,Nat.add_sub_cancel]
    apply encodeRun (t := u) _ space
    rw [ite_eq_left small]
    refine ⟨⟨pu,?_,?_⟩,?_,?_,?_,by omega⟩
    · rw [gu,gr,gg,gf,ge,gd,gc]; rfl
    · rw [gu,gr,gg,gf,ge,gd,gc,ga]; exact ptr
    · rw [dword,gu,gr,gg]; exact src
    · rw [hu.mem,he.mem,stored]
    · rw [dword,gu,gr,gg,gf,ge,gd]; rfl

theorem firstUnit (p : Reading s t 0x418e i k xs out)
    (space : i+1+out.length+4 ≤ k) (bound : n ≤ 0xffff)
    (ptr : gpr t 15 = unitSlot s) (stored : memLoad t.external (unitSlot s) 32 = BitVec.ofNat 32 n) :
    UnicodeCase s i (k+xs.length) out (unitResult n xs) := by
  have ea : gpr t 5 + (-44#64) = unitSlot s := by rw [p.bp]; rfl
  obtain ⟨a,ha,ga⟩ := x418e (CertCursor.start (p.site quotedFound)) (by rw [ea]; exact p.loaded.read p.info.unitArea)
  rw [ea,stored] at ga
  have word : dword a 14 = BitVec.ofNat 32 n := by rw [dword,ga]; exact ToolsArgs.narrow32 _
  obtain ⟨c,hc,gc,fc⟩ := x4192 ha
  obtain ⟨d,hd,gd⟩ := x4195 hc
  obtain ⟨zero,_,high⟩ := ToolsArgs.surrogate_checks bound
  rw [fc,word,zero] at hd
  have pd := p.later hd (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl)
    (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl)
  by_cases z : n = 0
  · rw [decide_eq_true z] at pd
    rw [unitResult,ite_eq_left (Or.inl z)]
    exact pd.reject (by omega)
  rw [decide_eq_false z] at pd
  obtain ⟨e,he,ge⟩ := x419b (CertCursor.start (pd.site quotedFound))
  obtain ⟨f,hf,gf⟩ := x419e he
  obtain ⟨g,hg,gg,fg⟩ := x41a3 hf
  obtain ⟨r,hr,gr⟩ := x41a8 hg
  have value : dword d 14 = BitVec.ofNat 32 n := by rw [dword,gd,gc]; exact word
  have mask : dword f 0 = BitVec.ofNat 32 n &&& 0xfffffc00 := by
    rw [dword,gf,dword,ge,value]
    change ((((BitVec.ofNat 32 n).setWidth 64).setWidth 32 &&& 0xfffffc00).setWidth 64).setWidth 32 = _
    rw [ToolsArgs.narrow32,ToolsArgs.narrow32]
  rw [fg,mask,show (BitVec.ofNat 32 n &&& 0xfffffc00 == 0xd800) =
    decide (0xd800 ≤ n ∧ n ≤ 0xdbff) from by simpa only [Bool.not_not] using congrArg Bool.not high] at hr
  have pr := pd.later hr (by rw [gr,gg,gf,ge]; rfl) (by rw [gr,gg,gf,ge]; rfl)
    (by rw [gr,gg,gf,ge]; rfl) (by rw [gr,gg,gf,ge]; rfl) (by rw [gr,gg,gf,ge]; rfl)
  have val : dword r 14 = BitVec.ofNat 32 n := by rw [dword,gr,gg,gf,ge]; exact value
  have keep : gpr r 15 = unitSlot s := by rw [gr,gg,gf,ge,gd,gc,ga]; exact ptr
  by_cases hi : 0xd800 ≤ n ∧ n ≤ 0xdbff
  · rw [decide_eq_true hi] at pr
    rw [unitResult,ite_eq_right (by omega),ite_eq_left hi]
    exact pairStart (t := r) ⟨pr,space,hi,val,keep⟩
  · rw [decide_eq_false hi] at pr
    simp only [unitResult,z,false_or,hi,ite_false]
    exact normalUnit pr space bound val keep (by rw [hr.mem,hd.mem,stored])
      (by rw [dword,gr,gg]; exact mask)

end

section
def AfterEscape (s : X86.State σ) (i endPos : Nat) (out : Bytes) : Option (Bytes × Bytes) → Prop
  | none => HighQuoteExit s i endPos none
  | some (bs,tail) => QuoteNext s i (endPos-tail.length) tail (out ++ bs)

variable [Separate σ] [StackModel σ]

theorem unicodeDispatch (p : EscAt s t 0x417b i k xs out 117) :
    UnicodeCase s i (k+xs.length) out (ToolsArgs.scalar xs) := by
  obtain ⟨a,ha,ga⟩ := x417b (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc⟩ := x417e ha
  have pc := p.toReading.later hc (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl)
    (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl)
  obtain ⟨d,w,edge⟩ := x4181 (pc.site quotedFound) pc.pushRoom
  have dest : gpr c 6 = unitSlot s := by rw [gc,ga]; exact p.slot
  obtain ⟨e,pe,code,slot,saved⟩ := pc.hex w edge (by decide) (Nat.lt_of_lt_of_le (by decide) p.wide)
    (by rw [gc,ga]; exact p.cur) (.inl dest)
  obtain ⟨f,hf,gf,ff⟩ := x4186 (CertCursor.start (pe.site quotedFound))
  obtain ⟨g,hg,gg⟩ := x4188 hf
  rw [ff,code,← ToolsArgs.hex4_eq] at hg
  have pg := pe.later hg (by rw [gg,gf]) (by rw [gg,gf])
    (by rw [gg,gf]) (by rw [gg,gf]) (by rw [gg,gf])
  have sum : k+xs.length = k+consumedHex xs+(hex4 xs).rest.length := by
    have := (ToolsArgs.hex4_suffix xs).1
    unfold consumedHex; omega
  rw [scalarResult]
  cases eq : (hex4 xs).written with
  | none =>
    have bad : (hex4 xs).result = none := by rw [HexResult.result,eq]; rfl
    rw [bad] at pg
    rw [bad]
    exact pg.reject (by omega)
  | some y =>
    have good : (hex4 xs).result = some (y,(hex4 xs).rest) := by rw [HexResult.result,eq]; rfl
    rw [good] at pg
    have written := slot y _ ((ToolsArgs.hex4_eq xs).symm.trans good)
    rw [dest] at written
    obtain ⟨len,bound,_⟩ := ToolsArgs.hex4_spec good
    have ptr : gpr g 15 = unitSlot s := by rw [gg,gf,saved 15 (by decide),gc,ga]; exact p.slot
    have space := p.space
    rw [good,sum]
    exact firstUnit pg (by omega) bound ptr (hg.mem.symm ▸ written)

theorem escapeRun (p : Slash s t i k xs out) (space : i+1+out.length ≤ k) :
    AfterEscape s i (k+1+xs.length) out (ToolsArgs.escape xs) := by
  cases xs with
  | nil => exact slashEnd p
  | cons b rest =>
    obtain ⟨a,pa⟩ := slashRead p space
    have h := escapeDispatch pa
    rw [List.length_cons,show k+1+(rest.length+1) = k+2+rest.length by omega]
    by_cases uni : b = 117
    · subst b
      rw [ite_eq_left rfl] at h
      obtain ⟨c,pc⟩ := h
      have ok := unicodeDispatch pc
      rw [ToolsArgs.escape,ToolsArgs.uEscape]
      cases eq : ToolsArgs.scalar rest with
      | none => rw [eq] at ok; exact ok
      | some pair => cases pair; rw [eq] at ok; exact ok
    · rw [ite_eq_right uni] at h
      rw [ToolsArgs.escapeByte_eq b rest uni]
      cases eq : ToolsArgs.escapeByte b with
      | none => rw [eq] at h; exact h
      | some v =>
        rw [eq] at h
        simp only [Option.map_some,AfterEscape,Nat.add_sub_cancel]
        exact h

end

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Quote
