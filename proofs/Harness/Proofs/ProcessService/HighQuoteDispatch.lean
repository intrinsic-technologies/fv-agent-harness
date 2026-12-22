import Harness.Proofs.ProcessService.HighQuoteState
import Harness.Proofs.ProcessService.HighQuoteEscapes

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
structure EscAt (s t : X86.State σ) (pc i k : Nat) (xs out : Bytes) (b : UInt8) : Prop
    extends Scanning s t pc i k xs out where
  space : i+1+out.length+2 ≤ k
  byteReg : gpr t 14 = extByte b

theorem EscAt.later (p : EscAt s t pc i k xs out b) (q : CertCursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4)
    (cur : gpr u 3 = gpr t 3) (dst : gpr u 13 = gpr t 13) (zero : gpr u 12 = gpr t 12)
    (mask : gpr u 7 = gpr t 7) (slot : gpr u 6 = gpr t 6) (val : gpr u 14 = gpr t 14) :
    EscAt s u j i k xs out b :=
  ⟨p.toScanning.later q bp sp cur dst zero mask slot,p.space,val.trans p.byteReg⟩

theorem EscAt.eqByte (p : EscAt s t pc i k xs out b) (z : UInt8) :
    (dword t 14 == z.toBitVec.setWidth 32) = decide (b = z) := by
  rw [dword,p.byteReg,eqExt]

variable [Separate σ] [StackModel σ]

theorem slashEnd (p : Slash s t i k [] out) : HighQuoteExit s i (k+1) none := by
  obtain ⟨a,ha,ga,fa⟩ := x412f (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc⟩ := x4132 ha
  rw [fa,p.addr,p.endPtr,List.length_nil,Nat.add_zero,beq_self_eq_true] at hc
  have pc := p.toReading.later hc (by rw [gc,ga]) (by rw [gc,ga])
    (by rw [gc,ga]) (by rw [gc,ga]) (by rw [gc,ga])
  exact pc.reject (by omega)

omit [StackModel σ] in
theorem slashRead (p : Slash s t i k (b::xs) out) (space : i+1+out.length ≤ k) :
    ∃ u, EscAt s u 0x4149 i (k+2) xs out b := by
  obtain ⟨a,ha,ga,fa⟩ := x412f (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc⟩ := x4132 ha
  have := p.limit
  have ne : rawAt (k+1) ≠ rawAt (k+1+(b::xs).length) := by
    rw [Ne,← BitVec.toNat_inj,rawAt_nat (by omega),rawAt_nat (by omega),List.length_cons]
    omega
  rw [fa,p.addr,p.endPtr,beq_eq_false_iff_ne.mpr ne] at hc
  obtain ⟨d,hd,gd⟩ := x4138 hc
  have pd := p.toScanning.later hd (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl)
    (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl)
    (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl)
  obtain ⟨e,w⟩ := x413c (pd.site quotedFound)
    (by rw [pd.cur]; exact pd.loaded.write p.info.posArea)
  have ptr : gpr d 1 = rawAt (k+2) := by
    rw [gd,gc,ga,p.stale,rawAt,rawAt,bump_add]; rfl
  rw [pd.cur,ptr] at w
  obtain ⟨pe,rd,byte⟩ := pd.consume w
  have se : Scanning s e 0x4140 i (k+2) xs out :=
    ⟨⟨pe,by rw [w.regs]; exact pd.cur,by rw [w.regs]; exact pd.dst,by rw [w.regs]; exact pd.zero⟩,
      by rw [w.regs]; exact pd.mask,by rw [w.regs]; exact pd.slot⟩
  have ea : gpr e 0 + 1 = rawAt (k+1) := by
    rw [w.regs,gd,gc,ga,rawAt_next,← p.stale]; rfl
  obtain ⟨f,hf,gf⟩ := x4140 (CertCursor.start (se.site quotedFound)) (ea.symm ▸ rd)
  rw [ea,byte,ext_eq] at gf
  have pf := se.later hf (by rw [gf]; rfl) (by rw [gf]; rfl)
    (by rw [gf]; rfl) (by rw [gf]; rfl) (by rw [gf]; rfl)
    (by rw [gf]; rfl) (by rw [gf]; rfl)
  have dest : gpr f 5 + (-44#64) = unitSlot s := by rw [pf.bp]; rfl
  obtain ⟨g,wg⟩ := x4145 (pf.site quotedFound)
    (by rw [dest]; exact pf.loaded.write p.info.unitArea)
  rw [dest] at wg
  obtain ⟨pg,_⟩ := pf.localWord wg
  exact ⟨g,⟨⟨pg,by rw [wg.regs]; exact pf.cur,by rw [wg.regs]; exact pf.dst,
    by rw [wg.regs]; exact pf.zero⟩,by rw [wg.regs]; exact pf.mask,
    by rw [wg.regs]; exact pf.slot⟩,by omega,by rw [wg.regs,gf]; rfl⟩

end

section
def ByteCase (s : X86.State σ) (i k : Nat) (xs out : Bytes) : Option UInt8 → Prop
  | none => HighQuoteExit s i (k+xs.length) none
  | some b => QuoteNext s i k xs (out ++ [b])

variable [Separate σ] [StackModel σ]

theorem backspaceCase (p : EscAt s t 0x41f0 i k xs out b) :
    ByteCase s i k xs out (if b = 98 then some 8 else none) := by
  obtain ⟨a,ha,ga,fa⟩ := x41f0 (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc⟩ := x41f4 ha
  rw [fa,show (0x62 : BitVec 32) = (98 : UInt8).toBitVec.setWidth 32 from rfl,p.eqByte] at hc
  have pc := p.later hc (by rw [gc,ga]) (by rw [gc,ga])
    (by rw [gc,ga]) (by rw [gc,ga]) (by rw [gc,ga])
    (by rw [gc,ga]) (by rw [gc,ga]) (by rw [gc,ga])
  split
  · next eq =>
    rw [decide_eq_true eq] at pc
    obtain ⟨d,hd,gd⟩ := x41fa (CertCursor.start (pc.site quotedFound))
    obtain ⟨e,he,ge⟩ := x4200 hd
    have pe := pc.toScanning.later he (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl)
      (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl)
      (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl)
    exact quoteByte (b := 8) pe (by have := p.space; omega) (by rw [octet,ge,gd]; rfl)
  · next ne =>
    rw [decide_eq_false ne] at pc
    exact pc.reject (by omega)

theorem slashLow (p : EscAt s t 0x41dd i k xs out b) :
    ByteCase s i k xs out (if b = 34 ∨ b = 47 ∨ b = 92 then some b
      else if b = 98 then some 8 else none) := by
  obtain ⟨a,ha,ga⟩ := x41dd (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc,fc⟩ := x41e1 ha
  obtain ⟨d,hd,gd⟩ := x41e4 hc
  have idx : gpr a 0 = slashIndex b := by rw [ga,p.byteReg]; rfl
  rw [fc,dword,idx,show (0x3a : BitVec 32).toNat = 58 from rfl] at hd
  have pd := p.later hd (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl)
    (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl)
    (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl)
  obtain ⟨_,_,range,mask⟩ := slashChecks b
  by_cases inside : 34 ≤ b ∧ b ≤ 92
  · rw [decide_eq_true (range.mpr inside)] at pd
    obtain ⟨e,he,ge,fe⟩ := x41e6 (CertCursor.start (pd.site quotedFound))
    obtain ⟨f,hf,gf⟩ := x41ea he
    rw [fe,pd.mask,gd,gc,idx,mask inside] at hf
    have pf := pd.later hf (by rw [gf,ge]) (by rw [gf,ge])
      (by rw [gf,ge]) (by rw [gf,ge]) (by rw [gf,ge])
      (by rw [gf,ge]) (by rw [gf,ge]) (by rw [gf,ge])
    split
    · next selected =>
      rw [decide_eq_true selected] at pf
      exact quoteByte (b := b) pf.toScanning (by have := p.space; omega)
        (by rw [octet,pf.byteReg,ext_low])
    · next other =>
      rw [decide_eq_false other] at pf
      exact backspaceCase pf
  · rw [decide_eq_false (fun h => inside (range.mp h))] at pd
    rw [ite_eq_right (show ¬(b = 34 ∨ b = 47 ∨ b = 92) by rintro (rfl|rfl|rfl) <;> exact inside (by decide))]
    exact backspaceCase pd

end

section
variable [Separate σ] [StackModel σ]

theorem slashFN (p : EscAt s t 0x4205 i k xs out b) :
    ByteCase s i k xs out (if b = 102 then some 12 else if b = 110 then some 10 else none) := by
  obtain ⟨a,ha,ga,fa⟩ := x4205 (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc⟩ := x4209 ha
  rw [fa,show (0x66 : BitVec 32) = (102 : UInt8).toBitVec.setWidth 32 from rfl,p.eqByte] at hc
  have pc := p.later hc (by rw [gc,ga]) (by rw [gc,ga])
    (by rw [gc,ga]) (by rw [gc,ga]) (by rw [gc,ga])
    (by rw [gc,ga]) (by rw [gc,ga]) (by rw [gc,ga])
  by_cases case102 : b = 102
  · rw [decide_eq_true case102] at pc
    obtain ⟨d,hd,gd⟩ := x4236 (CertCursor.start (pc.site quotedFound))
    obtain ⟨e,he,ge⟩ := x423c hd
    have pe := pc.toScanning.later he (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl)
      (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl)
      (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl)
    rw [ite_eq_left case102]
    exact quoteByte (b := 12) pe (by have := p.space; omega) (by rw [octet,ge,gd]; rfl)
  rw [decide_eq_false case102] at pc
  rw [ite_eq_right case102]
  obtain ⟨f,hf,gf,ff⟩ := x420b (CertCursor.start (pc.site quotedFound))
  obtain ⟨g,hg,gg⟩ := x420f hf
  rw [ff,show (0x6e : BitVec 32) = (110 : UInt8).toBitVec.setWidth 32 from rfl,pc.eqByte] at hg
  have pg := pc.later hg (by rw [gg,gf]) (by rw [gg,gf])
    (by rw [gg,gf]) (by rw [gg,gf]) (by rw [gg,gf])
    (by rw [gg,gf]) (by rw [gg,gf]) (by rw [gg,gf])
  by_cases case110 : b = 110
  · rw [decide_eq_true case110] at pg
    obtain ⟨h,hh,gh⟩ := x4215 (CertCursor.start (pg.site quotedFound))
    obtain ⟨r,hr,gr⟩ := x421b hh
    have pr := pg.toScanning.later hr (by rw [gr,gh]; rfl) (by rw [gr,gh]; rfl)
      (by rw [gr,gh]; rfl) (by rw [gr,gh]; rfl) (by rw [gr,gh]; rfl)
      (by rw [gr,gh]; rfl) (by rw [gr,gh]; rfl)
    rw [ite_eq_left case110]
    exact quoteByte (b := 10) pr (by have := p.space; omega) (by rw [octet,gr,gh]; rfl)
  rw [decide_eq_false case110] at pg
  rw [ite_eq_right case110]
  exact pg.reject (by omega)

theorem slashRT (p : EscAt s t 0x415d i k xs out b) :
    if b = 117 then ∃ u, EscAt s u 0x417b i k xs out b else
      ByteCase s i k xs out (if b = 114 then some 13 else if b = 116 then some 9 else none) := by
  obtain ⟨a,ha,ga,fa⟩ := x415d (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc⟩ := x4161 ha
  rw [fa,show (0x72 : BitVec 32) = (114 : UInt8).toBitVec.setWidth 32 from rfl,p.eqByte] at hc
  have pc := p.later hc (by rw [gc,ga]) (by rw [gc,ga])
    (by rw [gc,ga]) (by rw [gc,ga]) (by rw [gc,ga])
    (by rw [gc,ga]) (by rw [gc,ga]) (by rw [gc,ga])
  by_cases case114 : b = 114
  · rw [decide_eq_true case114] at pc
    obtain ⟨d,hd,gd⟩ := x422b (CertCursor.start (pc.site quotedFound))
    obtain ⟨e,he,ge⟩ := x4231 hd
    have pe := pc.toScanning.later he (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl)
      (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl)
      (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl)
    rw [ite_eq_right (by rw [case114]; decide : b ≠ 117),ite_eq_left case114]
    exact quoteByte (b := 13) pe (by have := p.space; omega) (by rw [octet,ge,gd]; rfl)
  rw [decide_eq_false case114] at pc
  rw [ite_eq_right case114]
  obtain ⟨f,hf,gf,ff⟩ := x4167 (CertCursor.start (pc.site quotedFound))
  obtain ⟨g,hg,gg⟩ := x416b hf
  rw [ff,show (0x74 : BitVec 32) = (116 : UInt8).toBitVec.setWidth 32 from rfl,pc.eqByte] at hg
  have pg := pc.later hg (by rw [gg,gf]) (by rw [gg,gf])
    (by rw [gg,gf]) (by rw [gg,gf]) (by rw [gg,gf])
    (by rw [gg,gf]) (by rw [gg,gf]) (by rw [gg,gf])
  by_cases case116 : b = 116
  · rw [decide_eq_true case116] at pg
    obtain ⟨h,hh,gh⟩ := x4220 (CertCursor.start (pg.site quotedFound))
    obtain ⟨r,hr,gr⟩ := x4226 hh
    have pr := pg.toScanning.later hr (by rw [gr,gh]; rfl) (by rw [gr,gh]; rfl)
      (by rw [gr,gh]; rfl) (by rw [gr,gh]; rfl) (by rw [gr,gh]; rfl)
      (by rw [gr,gh]; rfl) (by rw [gr,gh]; rfl)
    rw [ite_eq_right (by rw [case116]; decide : b ≠ 117),ite_eq_left case116]
    exact quoteByte (b := 9) pr (by have := p.space; omega) (by rw [octet,gr,gh]; rfl)
  rw [decide_eq_false case116] at pg
  rw [ite_eq_right case116]
  obtain ⟨u,hu,gu,fu⟩ := x4171 (CertCursor.start (pg.site quotedFound))
  obtain ⟨v,hv,gv⟩ := x4175 hu
  rw [fu,show (0x75 : BitVec 32) = (117 : UInt8).toBitVec.setWidth 32 from rfl,pg.eqByte] at hv
  have pv := pg.later hv (by rw [gv,gu]) (by rw [gv,gu])
    (by rw [gv,gu]) (by rw [gv,gu]) (by rw [gv,gu])
    (by rw [gv,gu]) (by rw [gv,gu]) (by rw [gv,gu])
  split
  · next eq => rw [decide_eq_true eq] at pv; exact ⟨v,pv⟩
  · next ne => rw [decide_eq_false ne] at pv; exact pv.reject (by omega)

theorem escapeDispatch (p : EscAt s t 0x4149 i k xs out b) :
    if b = 117 then ∃ u, EscAt s u 0x417b i k xs out b else
      ByteCase s i k xs out (ToolsArgs.escapeByte b) := by
  obtain ⟨a,ha,ga,fa⟩ := x4149 (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc⟩ := x414d ha
  rw [fa,dword,p.byteReg,(slashChecks b).1] at hc
  have pc := p.later hc (by rw [gc,ga]) (by rw [gc,ga])
    (by rw [gc,ga]) (by rw [gc,ga]) (by rw [gc,ga])
    (by rw [gc,ga]) (by rw [gc,ga]) (by rw [gc,ga])
  unfold ToolsArgs.escapeByte
  by_cases lo : b ≤ 101
  · rw [decide_eq_true lo] at pc
    have ne : b ≠ 117 := by intro eq; rw [eq] at lo; exact (by decide : ¬ (117 : UInt8) ≤ 101) lo
    rw [ite_eq_right ne,ite_eq_left lo]
    exact slashLow pc
  rw [decide_eq_false lo] at pc
  rw [ite_eq_right lo]
  obtain ⟨d,hd,gd,fd⟩ := x4153 (CertCursor.start (pc.site quotedFound))
  obtain ⟨e,he,ge⟩ := x4157 hd
  rw [fd,dword,pc.byteReg,(slashChecks b).2.1] at he
  have pe := pc.later he (by rw [ge,gd]) (by rw [ge,gd])
    (by rw [ge,gd]) (by rw [ge,gd]) (by rw [ge,gd])
    (by rw [ge,gd]) (by rw [ge,gd]) (by rw [ge,gd])
  by_cases mid : b ≤ 113
  · rw [decide_eq_true mid] at pe
    have ne : b ≠ 117 := by intro eq; rw [eq] at mid; exact (by decide : ¬ (117 : UInt8) ≤ 113) mid
    rw [ite_eq_right ne,ite_eq_left mid]
    exact slashFN pe
  rw [decide_eq_false mid] at pe
  rw [ite_eq_right mid]
  exact slashRT pe

end

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Quote
