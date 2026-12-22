import Harness.Proofs.HighHttpChunkState

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u : Slot.CPU} {n k i j num used len pos : Nat} {env : Origin}
    {bs : List Bytes} {xs ys pre line : Bytes} {c : UInt8} {b : Option UInt8} {ans : Option Bytes}

theorem chunkFirstCert (p : At s 0x20f6) (ans : gpr s 0 = readWord b) :
    ∃ t, ProtectedPath s t (if b.isSome then 0x20fe else 0x21d5) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start p).plain (op := op20f6 p.wide) 0x20f8
    (pinned20f6 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op20f8 p.wide) 0x21d5 0x20fe 8
    (pinned20f8 p.wide) pa.ip rfl rfl
  have f : (CoreTransfer.status a).SF = (dword s 0 &&& dword s 0).msb := e.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,f,BitVec.and_self,dword,ans,readSign] at pt
  exact ⟨t,by cases b <;> exact pt,gt.trans ga⟩

theorem chunkIndexCert (q : FrameAt s 0x20fe) (a : ChunkTop s num pre xs k)
    (size : (gpr s 13).toNat = len) (pos : 0 < len) (room : pre.length+len ≤ bodyMax)
    (byte : gpr s 0 = readWord (some c)) :
    ∃ t, LocalPath s t 0x210e 32 ∧ ChunkByte t num pre.length len 0 pre xs k c := by
  have p := q.point.here
  obtain ⟨b,w⟩ := writeCell q (op := op20fe p.wide) 0x2101 68 (dword s 3)
    (pinned20fe p.wide) ⟨p.ip,q.write 68 4⟩ rfl rfl
  have h := w.run.here.point.here
  obtain ⟨d,pd,gd⟩ := (ProtectedPath.start h).edit (op := op2101 p.wide) 0x2104 14 ((dword b 3).setWidth 64)
    (pinned2101 p.wide) h.ip rfl rfl
  have prev : LocalPath b d 0x2104 0 := .path w.run.here pd
    (by change gpr d 4 = _; rw [gd]; rfl) (by rw [gd]; rfl)
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op2104 p.wide) 0x2108 14 (gpr d 14 + slot64 d 88)
    (pinned2104 p.wide) ⟨pd.ip,prev.here.read 88 8⟩ rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op2108 p.wide) 0x210c 15 (gpr e 13 + (-1#64))
    (pinned2108 p.wide) pe.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pf.edit (op := op210c p.wide) 0x210e 3
    ((dword f 3 ^^^ dword f 3).setWidth 64) (pinned210c p.wide) pf.ip rfl rfl
  rw [BitVec.xor_self] at gt
  have keep : Keep b t [3,14,15] := by
    intro r off; rw [gt,gf,ge,gd]; simp at off; simp [setReg,off]
  have last : LocalPath b t 0x210e 0 := .path w.run.here pt (keep 4 (by decide)) (keep 5 (by decide))
  have run := w.run.then (last.widen 32)
  have out : slot64 b 88 = rawPtr :=
    (show slot64 b 88 = slot64 s 88 from w.put.other q 88 64).trans a.out
  have val : slot32 b 68 = dword s 3 := w.put.value
  have zero : slot32 b 64 = slot32 s 64 := w.put.other q 64 32
  have base : ChunkBase t num pre xs k :=
    ⟨(last.body w.run.here).out.trans out,(last.body w.run.here).size.trans (zero.trans a.zero),
      by rw [dword,keep 12 (by decide),w.put.regs]; exact a.index,
      run.raw a.data a.bound,a.bound,run.ahead a.ahead,run.count.trans a.count,a.limit⟩
  refine ⟨t,run,⟨base,by rw [(last.body w.run.here).used,val,a.total],
    by rw [keep 13 (by decide),w.put.regs,size],room⟩,⟨?_,?_,by rw [gt]; rfl⟩,
    by rw [keep 0 (by decide),w.put.regs,byte],rfl⟩
  · have ptr : gpr d 14 = BitVec.ofNat 64 pre.length := by
      rw [gd,← a.total,BitVec.ofNat_toNat,dword,w.put.regs]; rfl
    rw [gt,gf,ge,ptr,(prev.body w.run.here).out,out]
    exact BitVec.add_comm _ _
  · have z : gpr e 13 = gpr s 13 := by rw [ge,gd,w.put.regs]; rfl
    rw [gt,gf,z]
    change (gpr s 13 + (-1#64)).toNat+1 = len
    rw [← BitVec.sub_eq_add_neg,BitVec.toNat_sub,size]
    have := (gpr s 13).isLt
    change (2^64 - 1 + len) % 2^64 + 1 = len
    omega

theorem chunkStoreCert (q : FrameAt s 0x210e)
    (a : ChunkByte s num used len pos pre xs k c) (more : pos < len) :
    ∃ t, RawByteCert s t 0x2112 pre c := by
  have p := q.point.here
  have addr : gpr s 14 + (gpr s 3 <<< (0 : Nat)) + 0#64 = bump rawPtr pre.length := by
    have v : gpr s 3 = BitVec.ofNat 64 pos := by
      rw [← a.cursor.idx,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [a.cursor.base,v,BitVec.shiftLeft_zero,BitVec.add_zero,a.prefixLen,bump,bump,
      BitVec.ofNat_add,BitVec.add_assoc]
  have room : pre.length < bodyMax := by have := a.part.room; rw [a.prefixLen]; omega
  have w := q.out.bytes _ room
  have value : octet s 0 = c.toBitVec := by
    rw [octet,a.byte,readWord,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  obtain ⟨t,pt,st⟩ := p.store (op := op210e p.wide) 0x2112
    (bump rawPtr pre.length) c.toBitVec w
    (by rw [q.out.address room]; exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
    (pinned210e p.wide) ⟨p.ip,by rw [← addr] at w; exact w⟩ rfl (by rw [← addr,← value]; rfl)
  have cert := CertStep.ofStep p (op210e p.wide) ⟨p.ip,by rw [← addr] at w; exact w⟩
    (pinned210e p.wide) (by decide) (by rw [pt.ip]; decide) st.next
  exact ⟨t,rawByteCert q pt cert st a.part.data room⟩

theorem chunkStoredCert (p : At s 0x2112) (a : ChunkIndex s used len pos)
    (eq : len = pos+1+n) :
    ∃ t, ProtectedPath s t (if n = 0 then 0x212c else 0x2117) ∧ gpr t = gpr s := by
  obtain ⟨b,pb,gb,e⟩ := (ProtectedPath.start p).plain (op := op2112 p.wide) 0x2115
    (pinned2112 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op2115 p.wide) 0x212c 0x2117 4
    (pinned2115 p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (gpr s 15) (gpr s 3) := sameFlags e.flags
  have test : (gpr s 15 == gpr s 3) = decide (n = 0) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,a.idx]
    have := a.last; omega
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,test] at pt
  simp only [decide_eq_true_eq] at pt
  exact ⟨t,pt,gt.trans gb⟩

theorem chunkNextCert (p : At s 0x211c) (v : gpr s 0 = readWord b)
    (more : (gpr s 3).toNat+1 < (gpr s 13).toNat) :
    ∃ t, ProtectedPath s t (if b.isSome then 0x210e else 0x21d5) ∧
      gpr t = setReg (gpr s) 3 (gpr s 3 + 1) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op211c p.wide) 0x211f 3 (gpr s 3+1)
    (pinned211c p.wide) p.ip rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pa.plain (op := op211f p.wide) 0x2121
    (pinned211f p.wide) pa.ip rfl rfl
  obtain ⟨u,pu,gu⟩ := pd.branch (op := op2121 p.wide) 0x210e 0x2123 9
    (pinned2121 p.wide) pd.ip rfl rfl
  have f : (CoreTransfer.status d).SF = (dword a 0 &&& dword a 0).msb := e.flags.2.2.2.2.1
  have val : gpr a 0 = readWord b := by rw [ga]; exact v
  rw [CoreTransfer.cond,condHolds_9,f,BitVec.and_self,dword,val,readSign,Bool.not_not] at pu
  have regs := gu.trans (gd.trans ga)
  cases b with
  | some c => exact ⟨u,pu,regs⟩
  | none =>
    change ProtectedPath s u 0x2123 at pu
    obtain ⟨w,pw,gw,ew⟩ := pu.plain (op := op2123 p.wide) 0x2126
      (pinned2123 p.wide) pu.ip rfl rfl
    obtain ⟨t,pt,gt⟩ := pw.branch (op := op2126 p.wide) 0x21d5 0x212c 2
      (pinned2126 p.wide) pw.ip rfl rfl
    have flags : CoreTransfer.status w = cmpSpec (gpr u 3) (gpr u 13) := sameFlags ew.flags
    have less : (gpr u 3).toNat < (gpr u 13).toNat := by
      rw [regs]
      change (gpr s 3+1).toNat < (gpr s 13).toNat
      rw [BitVec.toNat_add_of_lt (by exact Nat.lt_trans more (gpr s 13).isLt)]
      exact more
    rw [CoreTransfer.cond,condHolds_2,flags,Refine.cmpSpec_CF,decide_eq_true less] at pt
    exact ⟨t,pt,gt.trans (gw.trans regs)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
