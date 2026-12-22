import Harness.Proofs.HighHttpRaw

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

variable {s t u : Slot.CPU} {n k i j pos : Nat} {env : Origin} {bs : List Bytes}
    {xs ys pre raw written : Bytes} {c : UInt8} {b : Option UInt8}

structure CountStepCert (env : Origin) (s t : Slot.CPU) (pre : Bytes)
    (n : Nat) (c : UInt8) (xs : Bytes) : Prop where
  run : Fragment env s t (if n = 0 then 0x21ae else 0x21a1) [] pre.length [c]
  slots : BodySlots s t
  idx : (gpr t 14).toNat = pre.length+1
  count : (gpr t 3).toNat = pre.length+1+n
  clear : gpr t 13 = 0
  data : Resident t.external rawPtr (pre ++ [c])
  ahead : ReadAhead t xs

theorem countStoreCert (env : Origin) (q : FrameAt s 0x2190)
    (h : CountState s pre n c xs) : ∃ t, CountStepCert env s t pre n c xs := by
  have p := q.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op2190 p.wide) 0x2193 14 (gpr s 1)
    (pinned2190 p.wide) p.ip rfl rfl
  have la : LocalPath s a 0x2193 0 := .path q pa
    (by change gpr a 4 = _; rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op2193 p.wide) 0x2197 1 (slot64 a 88)
    (pinned2193 p.wide) ⟨pa.ip,la.here.read 88 8⟩ rfl rfl
  have lb : LocalPath s b 0x2197 0 := .path q pb
    (by change gpr b 4 = _; rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have base : gpr b 1 = rawPtr := by rw [gb,(la.body q).out,h.output]; rfl
  have idx : (gpr b 14).toNat = pre.length+1 := by rw [gb,ga]; exact h.idx
  have addr : gpr b 1 + (gpr b 14 <<< (0 : Nat)) + (-1#64) = bump rawPtr pre.length := by
    have val : gpr b 14 = BitVec.ofNat 64 (pre.length+1) := by
      rw [← idx,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [base,BitVec.shiftLeft_zero,val,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc]
    change rawPtr + (BitVec.ofNat 64 pre.length + 0#64) = _
    rw [BitVec.add_zero]; rfl
  have room : pre.length < bodyMax := by have := h.bound; omega
  have w := lb.here.out.bytes _ room
  have value : octet b 0 = c.toBitVec := by
    have v : gpr b 0 = readWord (some c) := by rw [gb,ga]; exact h.val
    rw [octet,v,readWord,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  obtain ⟨d,pd,st⟩ := pb.toAt.store (op := op2197 p.wide) 0x219c
    (bump rawPtr pre.length) c.toBitVec w
    (by rw [lb.here.out.address room]; exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
    (pinned2197 p.wide) ⟨pb.ip,by rw [← addr] at w; exact w⟩ rfl
    (by rw [← addr,← value]; rfl)
  have cert := CertStep.ofStep pb.toAt (op2197 p.wide)
    ⟨pb.ip,by rw [← addr] at w; exact w⟩ (pinned2197 p.wide)
    (by decide) (by rw [pd.ip]; decide) st.next
  have put := rawByteCert lb.here pd cert st (lb.raw h.data (by omega)) room
  obtain ⟨e,pe,ge,ee⟩ := (ProtectedPath.start pd).plain (op := op219c p.wide) 0x219f
    (pinned219c p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.branch (op := op219f p.wide) 0x21ae 0x21a1 4
    (pinned219f p.wide) pe.ip rfl rfl
  have f : CoreTransfer.status e = cmpSpec (gpr d 3) (gpr d 14) := sameFlags ee.flags
  have len : (gpr d 3).toNat = pre.length+1+n := by rw [st.regs,gb,ga]; exact h.count
  have pos : (gpr d 14).toNat = pre.length+1 := by rw [st.regs]; exact idx
  have eq : (gpr d 3 == gpr d 14) = decide (n = 0) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,len,pos]; omega
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,eq] at pt
  simp only [decide_eq_true_eq] at pt
  have mid := put.run.prepend (lb.step (env := env))
  have last := LocalPath.sameRegs mid.here pt (gt.trans ge)
  exact ⟨t,mid.after last.step,((lb.body q).then put.slots).then (last.body mid.here),
    by rw [gt,ge]; exact pos,by rw [gt,ge]; exact len,by rw [gt,ge,st.regs,gb,ga]; exact h.clear,
    by rw [pt.mem]; exact put.bytes,last.ahead (put.ahead (lb.ahead h.ahead))⟩

theorem countNextCert (q : FrameAt s 0x21a6) (ans : gpr s 0 = readWord b) :
    ∃ t, LocalPath s t (if b.isSome then 0x2190 else 0x21ae) 0 ∧
      gpr t = setReg (gpr s) 1 (gpr s 14 + 1) := by
  have p := q.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op21a6 p.wide) 0x21aa 1 (gpr s 14 + 1)
    (pinned21a6 p.wide) p.ip rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pa.plain (op := op21aa p.wide) 0x21ac
    (pinned21aa p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op21ac p.wide) 0x2190 0x21ae 9
    (pinned21ac p.wide) pd.ip rfl rfl
  have f : (CoreTransfer.status d).SF = (dword a 0 &&& dword a 0).msb := e.flags.2.2.2.2.1
  have v : gpr a 0 = readWord b := by rw [ga]; exact ans
  rw [CoreTransfer.cond,condHolds_9,f,BitVec.and_self,dword,v,readSign,Bool.not_not] at pt
  exact ⟨t,.path q pt (by change gpr t 4 = _; rw [gt,gd,ga]; rfl) (by rw [gt,gd,ga]; rfl),
    by rw [gt,gd,ga]⟩

theorem countExitCert (q : FrameAt s 0x21ae) :
    ∃ t, LocalPath s t (if (gpr s 14).toNat < (gpr s 3).toNat then 0x2164 else 0x21b3) 0 ∧
      gpr t = gpr s := by
  have p := q.point.here
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start p).plain (op := op21ae p.wide) 0x21b1
    (pinned21ae p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op21b1 p.wide) 0x2164 0x21b3 2
    (pinned21b1 p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 14) (gpr s 3) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF] at pt
  simp only [decide_eq_true_eq] at pt
  exact ⟨t,.sameRegs q pt (gt.trans ga),gt.trans ga⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
