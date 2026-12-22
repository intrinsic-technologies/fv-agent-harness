import Harness.Proofs.ProcessService.HighQuoteState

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
structure Encoding (s t : X86.State σ) (pc i k : Nat) (xs out : Bytes) (n : Nat) : Prop
    extends Scanning s t pc i k xs out where
  scalar : dword t 14 = BitVec.ofNat 32 n
  copy : memLoad t.external (unitSlot s) 32 = BitVec.ofNat 32 n
  header : dword t 1 = 0xe0
  bound : n ≤ 0x10ffff

theorem Encoding.later (p : Encoding s t pc i k xs out n) (q : CertCursor quotedCode t u j)
    (same : gpr u = gpr t) : Encoding s u j i k xs out n := by
  refine ⟨p.toScanning.later q ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_,?_,?_,p.bound⟩
  · rw [same]
  · rw [same]
  · rw [same]
  · rw [same]
  · rw [same]
  · rw [same]
  · rw [same]
  · rw [dword,same]; exact p.scalar
  · rw [q.mem,p.copy]
  · rw [dword,same]; exact p.header

variable [Separate σ]

theorem Encoding.output {next move finish : Nat}
    (p : Encoding s t pc i k xs out n) (q : CertCursor quotedCode t u j)
    (same : ∀ r, r ≠ 0 → r ≠ 14 → gpr u r = gpr t r)
    (space : i+1+out.length < k) (byte : octet u 14 = b.toBitVec)
    (store : Binary.Site quotedCode u j → DataWritable u (gpr u 13+0) 1 →
      ∃ a, Checked.PutBlock u a next (gpr u 13+0) (octet u 14))
    (inc : ∀ {a : X86.State σ}, CertCursor quotedCode a a next →
      ∃ w, CertCursor quotedCode a w move ∧ gpr w = setReg (gpr a) 13 (gpr a 13 + 1))
    (reload : ∀ {a w : X86.State σ}, CertCursor quotedCode a w move →
      DataReadable w (gpr w 5 + (-44#64)) 4 →
      ∃ v, CertCursor quotedCode a v finish ∧ gpr v = setReg (gpr w) 14
        ((memLoad w.external (gpr w 5 + (-44#64)) 32).setWidth 64)) :
    ∃ v, Encoding s v finish i k xs (out ++ [b]) n := by
  have pu := p.toScanning.later q (same 5 (by decide) (by decide)) (same 4 (by decide) (by decide))
    (same 3 (by decide) (by decide)) (same 13 (by decide) (by decide)) (same 12 (by decide) (by decide))
    (same 7 (by decide) (by decide)) (same 6 (by decide) (by decide))
  have ea : gpr u 13 + 0 = emitAt i out := by rw [pu.dst]; exact BitVec.add_zero _
  obtain ⟨a,w⟩ := store (pu.site quotedFound) (by rw [ea]; exact pu.loaded.write (pu.outputArea space))
  rw [ea,byte] at w
  have pa := pu.emit space w
  have atUnit : memLoad a.external (unitSlot s) 32 = BitVec.ofNat 32 n := by
    have := p.limit
    have := p.info.unit
    have := p.info.room.1
    have := tokenAt_nat (i := i) (by omega)
    have addr : (emitAt i out).toNat = (tokenAt i).toNat + out.length := bump_nat _ _ (by omega)
    have d : Changed u.external a.external (SpanAt (emitAt i out) 1) := by
      rw [w.mem]; exact change _ _ _ (by omega)
    rw [d.load _ _ (by omega) (by unfold SpanAt; intros; omega),q.mem,p.copy]
  obtain ⟨c,hc,gc⟩ := inc (CertCursor.start (pa.site quotedFound))
  have dest : gpr c 5 + (-44#64) = unitSlot s := by
    have bp : gpr c 5 = slotSP s 1 := by rw [gc]; exact pa.bp
    rw [bp]; rfl
  have live : Loaded c.external := hc.mem.symm ▸ pa.loaded
  obtain ⟨d,hd,gd⟩ := reload hc (by rw [dest]; exact live.read p.info.unitArea)
  rw [dest,hc.mem,atUnit] at gd
  have pd := pa.later hd (by rw [gd,gc]; rfl) (by rw [gd,gc]; rfl)
  refine ⟨d,⟨⟨pd,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_,p.bound⟩
  · rw [gd,gc,w.regs]; exact pu.cur
  · rw [gd,gc,w.regs,emitAt_next,← pu.dst]; rfl
  · rw [gd,gc,w.regs]; exact pu.zero
  · rw [gd,gc,w.regs]; exact pu.mask
  · rw [gd,gc,w.regs]; exact pu.slot
  · rw [dword,gd]; exact ToolsArgs.narrow32 _
  · rw [hd.mem,atUnit]
  · rw [dword,gd,gc,w.regs]
    change (gpr u 1).setWidth 32 = _
    rw [same 1 (by decide) (by decide)]; exact p.header

end

section
variable [Separate σ]
open ToolsArgs (narrow32)

theorem encodeTop (p : Encoding s t 0x42ce i k xs out n) (space : i+1+out.length < k) :
    ∃ v, Encoding s v 0x42e1 i k xs (out ++ [UInt8.ofNat (n/262144+240)]) n := by
  obtain ⟨a,ha,ga⟩ := x42ce (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc⟩ := x42d2 ha
  have bound := p.bound
  have shr : BitVec.ofNat 32 n >>> 18 = BitVec.ofNat 32 (n/262144) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,toWord32 bound,Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have byte : octet c 14 = (UInt8.ofNat (n/262144+240)).toBitVec := by
    rw [octet,gc]
    change (mergeGPR 8 (octet a 14 ||| 240) (gpr a 14)).setWidth 8 = _
    rw [setWidth_mergeGPR8,octet,ga,p.scalar,shr]
    exact (encodeBits ⟨n/262144,by omega⟩).2.2.2.2 (by dsimp; omega)
  exact p.output hc (by
    intro r _ ne
    rw [gc,ga]
    simp only [setReg,ite_eq_right ne]) space byte x42d6 (fun h => x42da h) (fun h => x42dd h)

theorem encodeHigh (p : Encoding s t 0x42ea i k xs out n) (space : i+1+out.length < k) :
    ∃ v, Encoding s v 0x430f i k xs (out ++ [UInt8.ofNat
      (if n < 65536 then n/4096+224 else n/4096%64+128)]) n := by
  obtain ⟨a,ha,ga,fa⟩ := x42ea (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc,fc⟩ := x42f1 ha
  obtain ⟨d,hd,gd⟩ := x42f6 hc
  obtain ⟨e,he,ge⟩ := x42f9 hd
  obtain ⟨f,hf,gf⟩ := x42fd he
  obtain ⟨g,hg,gg⟩ := x4301 hf
  have bound := p.bound
  have flag : cond c 2 = decide (n < 65536) := by rw [fc,fa,p.scalar,toWord32 bound]; rfl
  have front : dword f 0 = if n < 65536 then 224 else 128 := by
    rw [dword,gf,ge,gd,flag]
    change ((if decide (n < 65536) then dword c 1 else dword c 0).setWidth 64).setWidth 32 = _
    rw [narrow32,show dword c 1 = 224 by rw [dword,gc,ga]; exact p.header,
      show dword c 0 = 128 by rw [dword,gc]; rfl]
    simp only [decide_eq_true_eq]
  have src : dword d 14 = BitVec.ofNat 32 n := by rw [dword,gd,gc,ga]; exact p.scalar
  have part : dword f 14 = BitVec.ofNat 32 (n/4096%64) := by
    rw [dword,gf,dword,ge,src]
    change ((((BitVec.ofNat 32 n >>> 12).setWidth 64).setWidth 32 &&& 63).setWidth 64).setWidth 32 = _
    rw [narrow32,narrow32,six,toWord32 bound]
  have byte : octet g 14 = (UInt8.ofNat (if n < 65536 then n/4096+224 else n/4096%64+128)).toBitVec := by
    rw [octet,gg,part,front]
    by_cases lt : n < 65536
    · rw [ite_eq_left lt,ite_eq_left lt,Nat.mod_eq_of_lt (show n/4096 < 64 by omega)]
      exact (encodeBits ⟨n/4096,by omega⟩).1 (by dsimp; omega)
    · rw [ite_eq_right lt,ite_eq_right lt]
      exact (encodeBits ⟨n/4096%64,by omega⟩).2.1
  exact p.output hg (by
    intro r zero ne
    rw [gg,gf,ge,gd,gc,ga]
    simp only [setReg,ite_eq_right ne,ite_eq_right zero]) space byte x4304 (fun h => x4308 h) (fun h => x430b h)

end

section
variable [Separate σ]
open ToolsArgs (narrow32)

theorem encodeMid (p : Encoding s t 0x4318 i k xs out n) (space : i+1+out.length < k) :
    ∃ v, Encoding s v 0x4341 i k xs (out ++ [UInt8.ofNat
      (if n < 2048 then n/64+192 else n/64%64+128)]) n := by
  obtain ⟨a,ha,ga⟩ := x4318 (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc,fc⟩ := x431a ha
  obtain ⟨d,hd,gd⟩ := x4321 hc
  obtain ⟨e,he,ge⟩ := x4324 hd
  obtain ⟨f,hf,gf⟩ := x4327 he
  obtain ⟨g,hg,gg⟩ := x432b hf
  obtain ⟨r,hr,gr⟩ := x432f hg
  obtain ⟨u,hu,gu⟩ := x4332 hr
  have bound := p.bound
  have flag : cond c 2 = decide (n < 2048) := by
    rw [fc,show dword a 14 = BitVec.ofNat 32 n by rw [dword,ga]; exact p.scalar,toWord32 bound]; rfl
  have front : dword g 0 = if n < 2048 then 64 else 0 := by
    rw [dword,gg,gf,ge,dword,gd,flag,gc,ga,BitVec.xor_self]
    by_cases lt : n < 2048
    · rw [decide_eq_true lt,ite_eq_left lt]
      change (((mergeGPR 8 1 0).setWidth 32 <<< 6).setWidth 64).setWidth 32 = 64
      decide
    · rw [decide_eq_false lt,ite_eq_right lt]
      change (((mergeGPR 8 0 0).setWidth 32 <<< 6).setWidth 64).setWidth 32 = 0
      decide
  have src : dword e 14 = BitVec.ofNat 32 n := by rw [dword,ge,gd,gc,ga]; exact p.scalar
  have part : dword g 14 = BitVec.ofNat 32 (n/64%64) := by
    rw [dword,gg,dword,gf,src]
    change ((((BitVec.ofNat 32 n >>> 6).setWidth 64).setWidth 32 &&& 63).setWidth 64).setWidth 32 = _
    rw [narrow32,narrow32,six,toWord32 bound]
  have byte : octet u 14 = (UInt8.ofNat (if n < 2048 then n/64+192 else n/64%64+128)).toBitVec := by
    rw [octet,gu]
    change (mergeGPR 8 (octet r 14 ||| 128) (gpr r 14)).setWidth 8 = _
    rw [setWidth_mergeGPR8,octet,gr,part,front]
    by_cases lt : n < 2048
    · rw [ite_eq_left lt,ite_eq_left lt,Nat.mod_eq_of_lt (show n/64 < 64 by omega)]
      exact (encodeBits ⟨n/64,by omega⟩).2.2.1
    · rw [ite_eq_right lt,ite_eq_right lt]
      exact (encodeBits ⟨n/64%64,by omega⟩).2.2.2.1
  exact p.output hu (by
    intro r zero ne
    rw [gu,gr,gg,gf,ge,gd,gc,ga]
    simp only [setReg,ite_eq_right ne,ite_eq_right zero]) space byte x4336 (fun h => x433a h) (fun h => x433d h)

variable [StackModel σ]

theorem encodeLast (p : Encoding s t 0x4341 i k xs out n) (space : i+1+out.length < k) :
    QuoteNext s i k xs (out ++ [UInt8.ofNat (n%64+128)]) := by
  obtain ⟨a,ha,ga⟩ := x4341 (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc⟩ := x4345 ha
  have pc := p.toScanning.later hc (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl)
    (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl)
    (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl)
  have part : dword a 14 = BitVec.ofNat 32 (n%64) := by
    rw [dword,ga,p.scalar]
    have mask := six (BitVec.ofNat 32 n) 0
    rw [BitVec.ushiftRight_zero,toWord32 p.bound,Nat.pow_zero,Nat.div_one] at mask
    rw [mask]; exact narrow32 _
  apply quoteByte pc space
  rw [octet,gc,part]
  exact (encodeBits ⟨n%64,by omega⟩).2.1

end

section
variable [Separate σ] [StackModel σ]

theorem encodeLower (p : Encoding s t 0x430f i k xs out n) (space : i+1+out.length+2 ≤ k) :
    QuoteNext s i k xs (out ++ lowerBytes n) := by
  obtain ⟨a,ha,ga,fa⟩ := x430f (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc⟩ := x4316 ha
  rw [fa,p.scalar,toWord32 p.bound,show (0x80 : BitVec 32).toNat = 128 from rfl] at hc
  have pc := p.later hc (gc.trans ga)
  unfold lowerBytes
  split
  · next small =>
    rw [decide_eq_true small] at pc
    apply quoteByte pc.toScanning (by omega)
    have h := congrArg (BitVec.setWidth 8) pc.scalar
    rw [dword,BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32)] at h
    rw [octet,h]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,toWord32 pc.bound]; rfl
  · next large =>
    rw [decide_eq_false large] at pc
    obtain ⟨d,pd⟩ := encodeMid pc (by omega)
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      encodeLast pd (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)

theorem encodeRest (p : Encoding s t 0x42e1 i k xs out n) (space : i+1+out.length+3 ≤ k) :
    QuoteNext s i k xs (out ++ restBytes n) := by
  obtain ⟨a,ha,ga,fa⟩ := x42e1 (CertCursor.start (p.site quotedFound))
  obtain ⟨c,hc,gc⟩ := x42e8 ha
  rw [fa,p.scalar,toWord32 p.bound,show (0x800 : BitVec 32).toNat = 2048 from rfl] at hc
  have pc := p.later hc (gc.trans ga)
  unfold restBytes
  split
  · next small =>
    rw [decide_eq_true small] at pc
    exact encodeLower pc (by omega)
  · next large =>
    rw [decide_eq_false large] at pc
    obtain ⟨d,pd⟩ := encodeHigh pc (by omega)
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      encodeLower pd (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)

theorem encodeRun (p : Encoding s t (if n < 65536 then 0x42e1 else 0x42ce) i k xs out n)
    (space : i+1+out.length+4 ≤ k) : QuoteNext s i k xs (out ++ encodeScalar n) := by
  rw [encodedBytes]
  split
  · next small =>
    rw [ite_eq_left small] at p
    exact encodeRest p (by omega)
  · next large =>
    rw [ite_eq_right large] at p
    obtain ⟨d,pd⟩ := encodeTop p (by omega)
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      encodeRest pd (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)

end

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Quote
