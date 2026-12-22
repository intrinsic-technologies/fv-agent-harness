import Harness.Proofs.HighEmitState
import Harness.Proofs.HighEmitOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor)
open ToolsArgs (slotSP)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t : X86.State σ} {m : σ} {i j k : Nat} {bs xs : Bytes}

variable {n l : Nat} {ix : Word} {b : UInt8}

structure InRecord (s t : X86.State σ) (m : σ) (pc : Nat) (bs : Bytes) (i : Nat) : Prop
    extends Emitting s t m pc bs (rowIndex i) where
  index : gpr t 13 = BitVec.ofNat 64 i
  ptr : gpr t 15 = outPtr bs

structure LengthByte (s t : X86.State σ) (m : σ) (pc : Nat) (bs : Bytes) (i k : Nat) : Prop
    extends InRecord s t m pc bs i where
  data : gpr t 14 = recordAt s i 16
  shift : dword t 1 = BitVec.ofNat 32 k

variable [Separate σ]

theorem lengthStep (p : LengthByte s t m 0x3f19 bs i k)
    (len : field32 m (recordAt s i 16) n) (small : n < 2^32) (row : i < 8)
    (step : k ≤ 24) (room : bs.length < 1048576) :
    ∃ u, LengthByte s u m (if k+8 = 32 then 0x3f2c else 0x3f19)
      (bs ++ [(n/2^k).toUInt8]) i (k+8) := by
  have addr : gpr t 14 + 0 = recordAt s i 16 := by
    rw [p.data,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨b,hb,gb⟩ := x3f19 (CertCursor.start (p.site emitFound))
    (p.toEmitting.plain.rd row (by decide) (by decide) addr)
  rw [addr,p.toEmitting.plain.record row (by decide) (by decide),show memLoad m _ 32 = _ from len] at gb
  obtain ⟨c,hc,gc⟩ := x3f1c hb
  have val : dword b 0 = BitVec.ofNat 32 n := by
    rw [dword,gb]
    change ((BitVec.ofNat 32 n).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  have shift : shiftCount 32 (octet b 1) = k := by
    have low : octet b 1 = (BitVec.ofNat 32 k).setWidth 8 := by
      rw [← p.shift,dword,BitVec.setWidth_setWidth_of_le _ (by decide),octet,gb]; rfl
    rw [low,shiftCount,ite_eq_right (by decide),BitVec.toNat_setWidth,u32_nat (by omega)]
    omega
  rw [val,shift] at gc
  have pc := p.toEmitting.later hc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
    (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
  have dst : gpr c 15 = outPtr bs := by rw [gc,gb]; exact p.ptr
  have dest : gpr c 15 + 0 = outPtr bs := by
    rw [dst,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨d,w⟩ := x3f1e (pc.site emitFound) (pc.plain.wr room dest)
  have written : (gpr c 0).setWidth 8 = (n/2^k).toUInt8.toBitVec := by
    rw [gc]; exact lengthDigit small k
  have pd := pc.write room w dest written
  obtain ⟨e,he,ge⟩ := x3f21 (CertCursor.start (pd.site emitFound))
  obtain ⟨f,hf,gf⟩ := x3f24 he
  have cnt : dword e 1 = BitVec.ofNat 32 k := by rw [dword,ge,w.regs,gc,gb]; exact p.shift
  rw [cnt,show BitVec.ofNat 32 k + 8 = BitVec.ofNat 32 (k+8) from (BitVec.ofNat_add k 8).symm] at gf
  obtain ⟨g,hg,gg,fg⟩ := x3f27 hf
  obtain ⟨u,hu,gu⟩ := x3f2a hg
  have actual : dword f 1 = BitVec.ofNat 32 (k+8) := by
    rw [dword,gf]
    change ((BitVec.ofNat 32 (k+8)).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  have back : (if cond g 5 then 0x3f19 else 0x3f2c : Nat) =
      (if k+8 = 32 then 0x3f2c else 0x3f19) := by
    rw [fg,actual]
    by_cases eq : k+8 = 32
    · rw [ite_eq_left eq,eq]; rfl
    · have ne : BitVec.ofNat 32 (k+8) ≠ (32 : BitVec 32) := by
        rw [Ne,← BitVec.toNat_inj,u32_nat (by omega)]
        exact eq
      rw [beq_eq_false_iff_ne.mpr ne,ite_eq_right eq]; rfl
  rw [back] at hu
  have pu := pd.later hu (by rw [gu,gg,gf,ge]; rfl) (by rw [gu,gg,gf,ge]; rfl)
    (by rw [gu,gg,gf,ge]; rfl) (by rw [gu,gg,gf,ge]; rfl)
  refine ⟨u,⟨pu,?_,?_⟩,?_,?_⟩
  · rw [gu,gg,gf,ge,w.regs,gc,gb]; exact p.index
  · rw [gu,gg,gf,ge,w.regs,dst,out_byte]; rfl
  · rw [gu,gg,gf,ge,w.regs,gc,gb]; exact p.data
  · rw [dword,gu,gg]; exact actual

theorem emitLength (p : InRecord s t m 0x3f08 bs i)
    (len : field32 m (recordAt s i 16) n) (small : n < 2^32) (row : i < 8)
    (room : bs.length + 4 ≤ 1048576) :
    ∃ u, LengthByte s u m 0x3f2c (bs ++ le32 n) i 32 := by
  obtain ⟨b,hb,gb⟩ := x3f08 (CertCursor.start (p.site emitFound)) (p.read 48 8 (by decide) (by decide))
  have saved : memLoad t.external (gpr t 5 + (-48#64)) 64 = rowIndex i := by
    rw [p.bp]; exact p.saved
  rw [saved] at gb
  have val : gpr b 0 = rowIndex i := by rw [gb]; rfl
  obtain ⟨c,hc,gc⟩ := x3f0c hb
  rw [val] at gc
  obtain ⟨d,hd,gd⟩ := x3f14 hc
  have addr : gpr c 14 + gpr c 5 = recordAt s i 16 := by
    have base : gpr c 5 = slotSP s 1 := by rw [gc,gb]; exact p.bp
    rw [base,BitVec.add_comm,gc,recordAt,BitVec.add_assoc]; rfl
  rw [addr] at gd
  obtain ⟨e,he,ge⟩ := x3f17 hd
  rw [BitVec.xor_self] at ge
  have pe := p.toEmitting.later he (by rw [ge,gd,gc,gb]; rfl) (by rw [ge,gd,gc,gb]; rfl)
    (by rw [ge,gd,gc,gb]; rfl) (by rw [ge,gd,gc,gb]; rfl)
  have start : LengthByte s e m 0x3f19 bs i 0 :=
    ⟨⟨pe,by rw [ge,gd,gc,gb]; exact p.index,by rw [ge,gd,gc,gb]; exact p.ptr⟩,
      by rw [ge,gd]; rfl,by rw [dword,ge]; rfl⟩
  obtain ⟨f,pf⟩ := lengthStep start len small row (by decide) (by omega)
  obtain ⟨g,pg⟩ := lengthStep pf len small row (by decide) (by simp; omega)
  obtain ⟨h,ph⟩ := lengthStep pg len small row (by decide) (by simp; omega)
  obtain ⟨u,pu⟩ := lengthStep ph len small row (by decide) (by simp; omega)
  simp only [List.append_assoc,List.cons_append,List.nil_append,Nat.pow_zero,Nat.div_one,ite_true] at pu
  rw [le32]
  exact ⟨u,pu⟩

theorem emitPayload [StackModel σ] (p : LengthByte s t m 0x3f2c bs i 32)
    (ref : Reference m j l xs) (row : i < 8)
    (data : field32 m (recordAt s i 8) j) (len : field32 m (recordAt s i 16) xs.length)
    (fit : bs.length + xs.length ≤ 1048576) :
    ∃ u, InRecord s u m 0x3f5e (bs ++ xs) i := by
  have := ref.small
  have := ref.fits
  obtain ⟨b,hb,gb⟩ := x3f2c (CertCursor.start (p.site emitFound)) (p.read 48 8 (by decide) (by decide))
  have saved : memLoad t.external (gpr t 5 + (-48#64)) 64 = rowIndex i := by
    rw [p.bp]; exact p.saved
  rw [saved] at gb
  have pb := p.toEmitting.later hb (by rw [gb]; rfl) (by rw [gb]; rfl)
    (by rw [gb]; rfl) (by rw [gb]; rfl)
  have addr : gpr b 5 + (gpr b 0 <<< (2 : Nat)) + (-464#64) = recordAt s i 8 := by
    rw [pb.bp,gb]; rfl
  obtain ⟨c,hc,gc⟩ := x3f30 (CertCursor.start (pb.site emitFound)) (pb.plain.rd row (by decide) (by decide) addr)
  rw [addr,pb.plain.record row (by decide) (by decide),show memLoad m _ 32 = _ from data,
    u32_widen (by omega)] at gc
  have val : gpr c 0 = BitVec.ofNat 64 j := by rw [gc]; rfl
  obtain ⟨d,hd,gd⟩ := x3f37 hc
  rw [val,show (0 : Word) = 0#64 from rfl,rowAddress] at gd
  have pd := pb.later hd (by rw [gd,gc]; rfl) (by rw [gd,gc]; rfl)
    (by rw [gd,gc]; rfl) (by rw [gd,gc]; rfl)
  have ea : gpr d 12 + (gpr d 0 <<< (2 : Nat)) + 0xc = cell j 12 := by
    rw [pd.table,gd]; rfl
  obtain ⟨e,he,ge⟩ := x3f3b (CertCursor.start (pd.site emitFound)) (pd.loaded.read (ea.symm ▸ cell_area ref.small (by decide)))
  rw [ea,pd.plain.row ref.small ref.off,u32_widen (by omega)] at ge
  obtain ⟨f,hf,gf⟩ := x3f40 he
  obtain ⟨g,hg,gg⟩ := x3f47 hf
  have src : gpr f 6 + gpr f 0 = bump decoded l := by rw [BitVec.add_comm,gf,ge]; rfl
  rw [src] at gg
  have pg := pd.later hg (by rw [gg,gf,ge]; rfl) (by rw [gg,gf,ge]; rfl)
    (by rw [gg,gf,ge]; rfl) (by rw [gg,gf,ge]; rfl)
  have atLen : gpr g 14 + 0 = recordAt s i 16 := by
    rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero,gg,gf,ge,gd,gc,gb]; exact p.data
  obtain ⟨h,hh,gh⟩ := x3f4a (CertCursor.start (pg.site emitFound)) (pg.plain.rd row (by decide) (by decide) atLen)
  rw [atLen,pg.plain.record row (by decide) (by decide),show memLoad m _ 32 = _ from len,
    u32_widen ref.size] at gh
  obtain ⟨k,hk,gk⟩ := x3f4d hh
  have pk := pg.later hk (by rw [gk,gh]; rfl) (by rw [gk,gh]; rfl)
    (by rw [gk,gh]; rfl) (by rw [gk,gh]; rfl)
  have dst : gpr k 7 = outPtr bs := by rw [gk,gh,gg,gf,ge,gd,gc,gb]; exact p.ptr
  obtain ⟨v,w,call⟩ := x3f50 (pk.site emitFound) pk.pushRoom
  obtain ⟨z,pz,keep⟩ := pk.copy ref w (Nat.lt_of_lt_of_le (by decide) p.wide) dst
    (by rw [gk,gh,gg]; rfl) (by rw [gk,gh]; rfl) fit call
  have off : gpr z 14 + 0 = recordAt s i 16 := by
    rw [keep 14 (by decide),gk,gh]; exact atLen
  obtain ⟨r,hr,gr⟩ := x3f55 (CertCursor.start (pz.site emitFound)) (pz.plain.rd row (by decide) (by decide) off)
  rw [off,pz.plain.record row (by decide) (by decide),show memLoad m _ 32 = _ from len,
    u32_widen ref.size] at gr
  obtain ⟨y,hy,gy⟩ := x3f58 hr
  have ptr : gpr r 0 + gpr r 15 = outPtr (bs ++ xs) := by
    have old : gpr r 15 = outPtr bs := by
      have eq : gpr r 15 = gpr z 15 := by rw [gr]; rfl
      rw [eq,keep 15 (by decide),gk,gh,gg,gf,ge,gd,gc,gb]; exact p.ptr
    rw [BitVec.add_comm,old,gr,out_append]; rfl
  rw [ptr] at gy
  obtain ⟨u,hu,gu⟩ := x3f5b hy
  have pu := pz.later hu (by rw [gu,gy,gr]; rfl) (by rw [gu,gy,gr]; rfl)
    (by rw [gu,gy,gr]; rfl) (by rw [gu,gy,gr]; rfl)
  refine ⟨u,pu,?_,?_⟩
  · have eq : gpr u 13 = gpr z 13 := by rw [gu,gy,gr]; rfl
    rw [eq,keep 13 (by decide),gk,gh,gg,gf,ge,gd,gc,gb]; exact p.index
  · rw [gu,gy]; rfl

structure BeforeTag (s t : X86.State σ) (m : σ) (bs : Bytes) (i : Nat) (ix : Word) : Prop
    extends Emitting s t m 0x3e9b bs ix where
  index : gpr t 13 = BitVec.ofNat 64 i
  ptr : gpr t 15 = outPtr bs

structure Tagged (s t : X86.State σ) (m : σ) (pc : Nat) (bs : Bytes) (i : Nat) (tag : UInt8) : Prop
    extends Emitting s t m pc (bs ++ [tag]) (rowIndex i) where
  index : gpr t 13 = BitVec.ofNat 64 i
  ptr : gpr t 15 = outPtr bs

theorem emitTag (p : BeforeTag s t m bs i ix) (row : i < 8)
    (tag : field32 m (recordAt s i 0) b.toNat) (idField : field32 m (recordAt s i 4) j)
    (small : j ≤ 65536) (fit : bs.length < 1048576) :
    ∃ u, Tagged s u m (if j = 0 then 0x3f05 else 0x3ebe) bs i b := by
  obtain ⟨a,ha,ga⟩ := x3e9b (CertCursor.start (p.site emitFound))
  obtain ⟨c,hc,gc⟩ := x3ea3 ha
  have index : gpr a 1 + gpr a 13 = rowIndex i := by
    have eq : gpr a 13 = BitVec.ofNat 64 i := by rw [ga]; exact p.index
    rw [eq,ga,p.index]; exact scaledIndex _
  rw [index] at gc
  have pc := p.toEmitting.later hc (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl)
    (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl)
  have addr : gpr c 5 + (gpr c 1 <<< (2 : Nat)) + (-472#64) = recordAt s i 0 := by
    rw [pc.bp,gc]; rfl
  obtain ⟨d,hd,gd⟩ := x3ea6 (CertCursor.start (pc.site emitFound)) (pc.plain.rd row (by decide) (by decide) addr)
  rw [addr,pc.plain.record row (by decide) (by decide),tag.byte,byteTag] at gd
  have pd := pc.later hd (by rw [gd]; rfl) (by rw [gd]; rfl)
    (by rw [gd]; rfl) (by rw [gd]; rfl)
  have dst : gpr d 15 + 0 = outPtr bs := by
    rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero,gd,gc,ga]; exact p.ptr
  obtain ⟨e,we⟩ := x3ead (pd.site emitFound) (pd.plain.wr fit dst)
  have val : (gpr d 0).setWidth 8 = b.toBitVec := by
    rw [gd]
    change (mergeGPR 8 b.toBitVec (gpr c 0)).setWidth 8 = _
    rw [Refine.setWidth_mergeGPR _ _ (by decide) (by decide),BitVec.setWidth_eq]
  have pe := pd.write fit we dst val
  have writable : DataWritable e (gpr e 5 + (-48#64)) 8 := by
    have := pe.args.depth
    have := pe.args.room.2
    have := pe.args.localNat 48 (by decide)
    rw [pe.bp]
    exact pe.loaded.write (x := frameAt s 48) (.inr (.inl (by omega)))
  obtain ⟨f,wf⟩ := x3eb0 (pe.site emitFound) writable
  have pf := pe.save wf
  have reg : gpr e 1 = rowIndex i := by rw [we.regs,gd,gc]; rfl
  rw [reg] at pf
  have ea : gpr f 5 + (gpr f 1 <<< (2 : Nat)) + (-468#64) = recordAt s i 4 := by
    rw [pf.bp,wf.regs,reg]; rfl
  obtain ⟨g,hg,gg,fg⟩ := x3eb4 (CertCursor.start (pf.site emitFound)) (pf.plain.rd row (by decide) (by decide) ea)
  obtain ⟨u,hu,gu⟩ := x3ebc hg
  rw [fg,ea,pf.plain.record row (by decide) (by decide),show memLoad m _ 32 = _ from idField] at hu
  have cond : (BitVec.ofNat 32 j == 0) = decide (j = 0) := by
    by_cases z : j = 0
    · rw [z]; rfl
    · have ne : BitVec.ofNat 32 j ≠ 0 := by
        rw [Ne,← BitVec.toNat_inj,u32_nat (by omega)]; exact z
      rw [beq_eq_false_iff_ne.mpr ne,decide_eq_false z]
  simp only [cond,decide_eq_true_eq] at hu
  refine ⟨u,pf.later hu (by rw [gu,gg]) (by rw [gu,gg]) (by rw [gu,gg]) (by rw [gu,gg]),?_,?_⟩
  · rw [gu,gg,wf.regs,we.regs,gd,gc,ga]; exact p.index
  · rw [gu,gg,wf.regs,we.regs,gd,gc,ga]; exact p.ptr

theorem noId (p : Tagged s t m 0x3f05 bs i b) :
    ∃ u, InRecord s u m 0x3f08 (bs ++ [b]) i := by
  obtain ⟨u,hu,gu⟩ := x3f05 (CertCursor.start (p.site emitFound))
  have pu := p.toEmitting.later hu (by rw [gu]; rfl) (by rw [gu]; rfl)
    (by rw [gu]; rfl) (by rw [gu]; rfl)
  refine ⟨u,pu,?_,?_⟩
  · rw [gu]; exact p.index
  · rw [gu,p.ptr,out_byte]; rfl

structure SizedId (s t : X86.State σ) (m : σ) (bs : Bytes) (i : Nat) (tag : UInt8) (n : Nat) : Prop
    extends Emitting s t m 0x3ed9 (bs ++ [tag,n.toUInt8]) (rowIndex i) where
  index : gpr t 13 = BitVec.ofNat 64 i
  ptr : gpr t 15 = outPtr bs
  dst : gpr t 7 = outPtr (bs ++ [tag,n.toUInt8])
  slot : gpr t 14 = recordAt s i 4

theorem emitIdLength (p : Tagged s t m 0x3ebe bs i b)
    (row : i < 8) (len : field32 m (recordAt s i 12) n)
    (fit : bs.length + 2 ≤ 1048576) : ∃ u, SizedId s u m bs i b n := by
  obtain ⟨a,ha,ga⟩ := x3ebe (CertCursor.start (p.site emitFound)) (p.read 48 8 (by decide) (by decide))
  have saved : memLoad t.external (gpr t 5 + (-48#64)) 64 = rowIndex i := by
    rw [p.bp]; exact p.saved
  rw [saved] at ga
  have val : gpr a 0 = rowIndex i := by rw [ga]; rfl
  obtain ⟨c,hc,gc⟩ := x3ec2 ha
  rw [val] at gc
  obtain ⟨d,hd,gd⟩ := x3eca hc
  have addr : gpr c 14 + gpr c 5 = recordAt s i 4 := by
    have base : gpr c 5 = slotSP s 1 := by rw [gc,ga]; exact p.bp
    rw [base,BitVec.add_comm,gc,recordAt,BitVec.add_assoc]; rfl
  rw [addr] at gd
  have pd := p.toEmitting.later hd (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl)
    (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl)
  have slot : gpr d 14 + 8 = recordAt s i 12 := by rw [gd]; exact idSizeAddr
  obtain ⟨e,he,ge⟩ := x3ecd (CertCursor.start (pd.site emitFound)) (pd.plain.rd row (by decide) (by decide) slot)
  rw [slot,pd.plain.record row (by decide) (by decide),len.byte] at ge
  obtain ⟨f,hf,gf⟩ := x3ed1 he
  have pf := pd.later hf (by rw [gf,ge]; rfl) (by rw [gf,ge]; rfl)
    (by rw [gf,ge]; rfl) (by rw [gf,ge]; rfl)
  have dst : gpr f 15 + 1 = outPtr (bs ++ [b]) := by
    have eq : gpr f 15 = outPtr bs := by rw [gf,ge,gd,gc,ga]; exact p.ptr
    rw [eq,out_byte]
  have ok : (bs ++ [b]).length < 1048576 := by simp; omega
  obtain ⟨u,w⟩ := x3ed5 (pf.site emitFound) (pf.plain.wr ok dst)
  have size : (gpr f 0).setWidth 8 = n.toUInt8.toBitVec := by
    rw [gf,ge]
    change (mergeGPR 8 n.toUInt8.toBitVec (gpr d 0)).setWidth 8 = _
    rw [Refine.setWidth_mergeGPR _ _ (by decide) (by decide),BitVec.setWidth_eq]
  have pu := pf.write ok w dst size
  rw [List.append_assoc] at pu
  refine ⟨u,pu,?_,?_,?_,?_⟩
  · rw [w.regs,gf,ge,gd,gc,ga]; exact p.index
  · rw [w.regs,gf,ge,gd,gc,ga]; exact p.ptr
  · have eq : gpr e 15 = outPtr bs := by rw [ge,gd,gc,ga]; exact p.ptr
    rw [w.regs,gf,eq,twoBytes]; rfl
  · rw [w.regs,gf,ge,gd]; rfl

theorem emitId [StackModel σ] (p : SizedId s t m bs i b xs.length)
    (ref : Reference m j l xs) (row : i < 8)
    (id : field32 m (recordAt s i 4) j) (len : field32 m (recordAt s i 12) xs.length)
    (fit : bs.length + 2 + xs.length ≤ 1048576) :
    ∃ u, InRecord s u m 0x3f08 (bs ++ [b,xs.length.toUInt8] ++ xs) i := by
  have := ref.small
  have := ref.fits
  have addr : gpr t 14 + 0 = recordAt s i 4 := by
    rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero,p.slot]
  obtain ⟨a,ha,ga⟩ := x3ed9 (CertCursor.start (p.site emitFound)) (p.toEmitting.plain.rd row (by decide) (by decide) addr)
  rw [addr,p.toEmitting.plain.record row (by decide) (by decide),show memLoad m _ 32 = _ from id,
    u32_widen (by omega)] at ga
  have val : gpr a 0 = BitVec.ofNat 64 j := by rw [ga]; rfl
  obtain ⟨c,hc,gc⟩ := x3edc ha
  rw [val,show (0 : Word) = 0#64 from rfl,rowAddress] at gc
  have pc := p.toEmitting.later hc (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl)
    (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl)
  have ea : gpr c 12 + (gpr c 0 <<< (2 : Nat)) + 0xc = cell j 12 := by
    rw [pc.table,gc]; rfl
  obtain ⟨d,hd,gd⟩ := x3ee0 (CertCursor.start (pc.site emitFound)) (pc.loaded.read (ea.symm ▸ cell_area ref.small (by decide)))
  rw [ea,pc.plain.row ref.small ref.off,u32_widen (by omega)] at gd
  obtain ⟨e,he,ge⟩ := x3ee5 hd
  obtain ⟨f,hf,gf⟩ := x3eec he
  have src : gpr e 6 + gpr e 0 = bump decoded l := by rw [BitVec.add_comm,ge,gd]; rfl
  rw [src] at gf
  have pf := pc.later hf (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
    (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
  have atLen : gpr f 14 + 8 = recordAt s i 12 := by
    have eq : gpr f 14 = recordAt s i 4 := by rw [gf,ge,gd,gc,ga]; exact p.slot
    rw [eq,idSizeAddr]
  obtain ⟨g,hg,gg⟩ := x3eef (CertCursor.start (pf.site emitFound)) (pf.plain.rd row (by decide) (by decide) atLen)
  rw [atLen,pf.plain.record row (by decide) (by decide),show memLoad m _ 32 = _ from len,
    u32_widen ref.size] at gg
  have pg := pf.later hg (by rw [gg]; rfl) (by rw [gg]; rfl)
    (by rw [gg]; rfl) (by rw [gg]; rfl)
  obtain ⟨v,w,call⟩ := x3ef3 (pg.site emitFound) pg.pushRoom
  obtain ⟨z,pz,keep⟩ := pg.copy ref w (Nat.lt_of_lt_of_le (by decide) p.wide)
    (by rw [gg,gf,ge,gd,gc,ga]; exact p.dst) (by rw [gg,gf]; rfl) (by rw [gg]; rfl)
    (by rw [List.length_append]; exact fit) call
  have off : gpr z 14 + 8 = recordAt s i 12 := by rw [keep 14 (by decide),gg]; exact atLen
  obtain ⟨h,hh,gh⟩ := x3ef8 (CertCursor.start (pz.site emitFound)) (pz.plain.rd row (by decide) (by decide) off)
  rw [off,pz.plain.record row (by decide) (by decide),show memLoad m _ 32 = _ from len,
    u32_widen ref.size] at gh
  obtain ⟨k,hk,gk⟩ := x3efc hh
  obtain ⟨r,hr,gr⟩ := x3eff hk
  obtain ⟨u,hu,gu⟩ := x3f03 hr
  have pu := pz.later hu (by rw [gu,gr,gk,gh]; rfl) (by rw [gu,gr,gk,gh]; rfl)
    (by rw [gu,gr,gk,gh]; rfl) (by rw [gu,gr,gk,gh]; rfl)
  refine ⟨u,pu,?_,?_⟩
  · have eq : gpr u 13 = gpr z 13 := by rw [gu,gr,gk,gh]; rfl
    rw [eq,keep 13 (by decide),gg,gf,ge,gd,gc,ga]; exact p.index
  · have old : gpr h 15 = outPtr bs := by
      have eq : gpr h 15 = gpr z 15 := by rw [gh]; rfl
      rw [eq,keep 15 (by decide),gg,gf,ge,gd,gc,ga]; exact p.ptr
    rw [gu,gr,gk,old,gh,out_append,twoBytes]
    change outPtr bs + BitVec.ofNat 64 xs.length + 2 = outPtr bs + 2 + BitVec.ofNat 64 xs.length
    rw [BitVec.add_assoc,BitVec.add_comm _ (2 : Word),← BitVec.add_assoc]

variable [StackModel σ] {item : Item}

theorem emitBody (p : InRecord s t m 0x3f08 bs i) (data : Payload s m i xs) (row : i < 8)
    (fit : bs.length + 4 + xs.length ≤ 1048576) :
    ∃ u, InRecord s u m 0x3f5e (bs ++ le32 xs.length ++ xs) i := by
  obtain ⟨j,l,ref,loc,len⟩ := data
  obtain ⟨u,q⟩ := emitLength p len ref.size row (by omega)
  exact emitPayload q ref row loc len (by rw [List.length_append]; exact fit)

theorem emitRecord (p : BeforeTag s t m bs i ix) (r : Staged s m i item) (row : i < 8)
    (fit : bs.length + item.encode.length ≤ 1048576) :
    ∃ u, InRecord s u m 0x3f5e (bs ++ item.encode) i := by
  cases r with
  | @message bytes tag absent data =>
    simp only [Item.encode,Frame.bytes,Frame.header,List.length_append,List.length_cons,
      le32,List.length_nil] at fit
    obtain ⟨v,pv⟩ := emitTag (b := 7) p row tag absent (by decide) (by omega)
    obtain ⟨w,pw⟩ := noId pv
    have body := emitBody pw data row (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
    simpa only [List.append_assoc,List.cons_append,List.nil_append,Item.encode,Frame.bytes,Frame.header] using body
  | @call c j l tag present id len ref data =>
    simp only [Item.encode,List.length_append,List.length_cons,le32,List.length_nil] at fit
    obtain ⟨v,pv⟩ := emitTag p row tag id ref.small (by omega)
    rw [ite_eq_right present] at pv
    obtain ⟨w,pw⟩ := emitIdLength pv row len (by omega)
    obtain ⟨y,py⟩ := emitId pw ref row id len (by omega)
    have body := emitBody py data row (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
    simpa only [List.append_assoc,Item.encode] using body

omit [StackModel σ] in
theorem nextRecord (p : InRecord s t m 0x3f5e bs i)
    (count : field32 m (frameAt s 480) n) (row : i < n) (small : n ≤ 8) :
    (if i+1 < n then ∃ u, BeforeTag s u m bs (i+1) (rowIndex i)
      else ∃ u, Emitting s u m 0x3f70 bs (rowIndex i)) := by
  obtain ⟨a,ha,ga⟩ := x3f5e (CertCursor.start (p.site emitFound))
  rw [p.index,rowStep] at ga
  have pa := p.toEmitting.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
    (by rw [ga]; rfl) (by rw [ga]; rfl)
  have loc := p.args.localNat 480 (by decide)
  have := p.args.depth
  have cnt : memLoad a.external (gpr a 5 + (-480#64)) 32 = BitVec.ofNat 32 n := by
    rw [pa.bp]
    exact (pa.plain.field (x := frameAt s 480) (by omega) (by omega)).trans count
  obtain ⟨c,hc,gc⟩ := x3f61 (CertCursor.start (pa.site emitFound)) (pa.read 480 4 (by decide) (by decide))
  rw [cnt,u32_widen (by omega)] at gc
  obtain ⟨d,hd,gd,fd⟩ := x3f67 hc
  obtain ⟨u,hu,gu⟩ := x3f6a hd
  have inc : gpr c 13 = BitVec.ofNat 64 (i+1) := by rw [gc,ga]; rfl
  have num : gpr c 0 = BitVec.ofNat 64 n := by rw [gc]; rfl
  rw [fd,inc,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hu
  have pu := pa.later hu (by rw [gu,gd,gc]; rfl) (by rw [gu,gd,gc]; rfl)
    (by rw [gu,gd,gc]; rfl) (by rw [gu,gd,gc]; rfl)
  split
  · next lt =>
    rw [decide_eq_true lt] at pu
    exact ⟨u,pu,by rw [gu,gd,inc],by rw [gu,gd,gc,ga]; exact p.ptr⟩
  · next ge =>
    rw [decide_eq_false ge] at pu
    exact ⟨u,pu⟩

theorem emitRows {items : List Item} (p : BeforeTag s t m bs i ix)
    (count : field32 m (frameAt s 480) n) (small : n ≤ 8)
    (left : i + items.length = n) (row : i < n) (rs : Records s m i items)
    (fit : bs.length + (items.flatMap Item.encode).length ≤ 1048576) :
    ∃ u ix', Emitting s u m 0x3f70 (bs ++ items.flatMap Item.encode) ix' := by
  induction rs generalizing t bs ix with
  | nil => simp only [List.length_nil] at left; omega
  | @cons i x xs r rest ih =>
    rw [List.length_cons] at left
    rw [List.flatMap_cons,List.length_append] at fit
    obtain ⟨u,pu⟩ := emitRecord p r (by omega) (by omega)
    have next := nextRecord pu count row small
    rw [List.flatMap_cons,← List.append_assoc]
    split at next
    · next lt =>
      obtain ⟨v,pv⟩ := next
      exact ih pv (by omega) lt (by rw [List.length_append]; omega)
    · next ge =>
      obtain ⟨v,pv⟩ := next
      have nil := List.length_eq_zero_iff.mp (show xs.length = 0 by omega)
      rw [nil,List.flatMap_nil,List.append_nil]
      exact ⟨v,_,pv⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
