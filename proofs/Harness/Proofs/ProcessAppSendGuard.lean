import Harness.Proofs.ProcessAppSendCount

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Secure
open Http.Cpu (At)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t u root : Slot.CPU} {n : Nat} {vs : List Word} {xs : Bytes}

theorem doneStep (p : At s 0x1777) :
    ∃ t, Path s t 0x177c ∧ stackPtr t = stackPtr s ∧ gpr t 3 = 1 := by
  obtain ⟨t,pt,gt⟩ := (Path.start p).edit (op := op1777 p.wide) 0x177c 3 1
    (pinned1777 p.wide) p.ip rfl rfl
  exact ⟨t,pt,by change gpr t 4 = _; rw [gt]; rfl,by rw [gt]; rfl⟩

theorem sendGuard (p : Secure.Point s 0x170b 6 vs) (payload : Payload s (gpr s 7) xs)
    (len : (gpr s 6).toNat = xs.length) :
    (∃ t, Path s t 0x177c ∧ stackPtr t = stackPtr s ∧ gpr t 3 = 0 ∧
      memLoad s.external verifiedAddr 8 ≠ 1) ∨
    (∃ t, Path s t 0x177c ∧ stackPtr t = stackPtr s ∧ gpr t 3 = 1 ∧
      xs = [] ∧ memLoad s.external verifiedAddr 8 = 1) ∨
    (∃ t, Path s t 0x1728 ∧ stackPtr t = stackPtr s ∧ Secure.Sending t xs) := by
  obtain ⟨a,pa,ga⟩ := (Path.start p.here).edit (op := op170b p.wide) 0x170d 3
    ((dword s 3 ^^^ dword s 3).setWidth 64) (pinned170b p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op170d p.wide) 0x1714 (pinned170d p.wide)
    ⟨pa.ip,p.acc.verified.of_external_eq pa.mem⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op1714 p.wide) 0x177c 0x1716 5
    (pinned1714 p.wide) pb.ip rfl rfl
  have test : cond b 5 = !(memLoad s.external verifiedAddr 8 == 1) := by
    have f : CoreTransfer.status b = cmpSpec (memLoad a.external verifiedAddr 8) 1 :=
      sameFlags eb.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,pa.mem]
  rw [test] at pc
  have sp : stackPtr c = stackPtr s := by change gpr c 4 = _; rw [gc,gb,ga]; rfl
  have z : gpr c 3 = 0 := by rw [gc,gb,ga,BitVec.xor_self]; rfl
  by_cases one : memLoad s.external verifiedAddr 8 = 1
  case neg =>
    rw [show (memLoad s.external verifiedAddr 8 == 1) = false from
      Bool.eq_false_iff.mpr (mt beq_iff_eq.mp one)] at pc
    exact .inl ⟨c,pc,sp,z,one⟩
  right
  rw [one] at pc
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op1716 p.wide) 0x1719 14 (gpr c 6)
    (pinned1716 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op1719 p.wide) 0x171c
    (pinned1719 p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.branch (op := op171c p.wide) 0x1777 0x171e 4
    (pinned171c p.wide) pe.ip rfl rfl
  have same : gpr d 6 = gpr s 6 := by rw [gd,gc,gb,ga]; rfl
  have zero : cond e 4 = decide (xs.length = 0) := by
    have flag : (CoreTransfer.status e).ZF = ((gpr d 6 &&& gpr d 6) == 0) := ee.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,flag,BitVec.and_self,same,Bool.eq_iff_iff,beq_iff_eq,
      ← BitVec.toNat_inj,len,decide_eq_true_eq]; rfl
  rw [zero] at pf
  by_cases empty : xs.length = 0
  · rw [decide_eq_true empty] at pf
    have spf : stackPtr f = stackPtr s := by change gpr f 4 = _; rw [gf,ge,gd]; exact sp
    obtain ⟨t,pt,spt,ans⟩ := doneStep pf.toAt
    exact .inl ⟨t,pf.join pt,spt.trans spf,ans,List.length_eq_zero_iff.mp empty,one⟩
  rw [decide_eq_false empty] at pf
  obtain ⟨g,pg,gg⟩ := pf.edit (op := op171e p.wide) 0x1721 15 (gpr f 7)
    (pinned171e p.wide) pf.ip rfl rfl
  obtain ⟨l,pl,gl⟩ := pg.edit (op := op1721 p.wide) 0x1728 12 streamAddr
    (pinned1721 p.wide) pg.ip rfl rfl
  have spl : stackPtr l = stackPtr s := by change gpr l 4 = _; rw [gl,gg,gf,ge,gd]; exact sp
  have r : Secure.Sending l xs := by
    refine ⟨by rw [gl]; rfl,?_,?_,by omega,by rw [gl,gg,gf,ge,gd]; exact z,by rw [pl.mem,one]⟩
    · have buf : gpr l 15 = gpr s 7 := by rw [gl,gg,gf,ge,gd,gc,gb,ga]; rfl
      rw [buf]
      exact payload.move (.same pl.mem) (by rw [spl]; exact Nat.le_refl _)
    · rw [gl,gg,gf,ge,gd,gc,gb,ga]; exact len
  exact .inr ⟨l,pl,spl,r⟩

theorem resume (p : Secure.Point s 0x1764 6 vs) (r : Secure.Sending s xs)
    (limit : (gpr s 13).toNat = part xs) :
    (∃ t, Path s t 0x177c ∧ stackPtr t = stackPtr s ∧ gpr t 3 = 0 ∧
      ¬writeOK (dword s 0) xs) ∨
    (writeOK (dword s 0) xs ∧
      ((∃ t, Path s t 0x177c ∧ stackPtr t = stackPtr s ∧ gpr t 3 = 1 ∧
        xs.drop (dword s 0).toNat = []) ∨
       (∃ t, Path s t 0x1728 ∧ stackPtr t = stackPtr s ∧
        Secure.Sending t (xs.drop (dword s 0).toNat) ∧
        (xs.drop (dword s 0).toNat).length < xs.length))) := by
  rcases AppSend.writeCheck p.here limit with ⟨t,ht,kt,bad⟩|⟨a,ha,ka,good,count⟩
  · exact .inl ⟨t,ht,kt 4 (by decide),(kt 3 (by decide)).trans r.failed,bad⟩
  obtain ⟨pos,bound⟩ := positiveCount good
  obtain ⟨b,hb,kb,ptr,len⟩ := AppSend.advanceWrite ha.toAt count
    (xs := xs) (by rw [ka 14 (by decide),r.remaining]) bound
  have sp : stackPtr b = stackPtr s :=
    (kb 4 (by decide)).trans (ka 4 (by decide))
  have mem := hb.mem.trans ha.mem
  refine .inr ⟨good,?_⟩
  split at hb
  · rename_i full
    obtain ⟨t,pt,spt,ans⟩ := doneStep hb.toAt
    exact .inl ⟨t,(ha.join hb).join pt,spt.trans sp,ans,by rw [full,List.drop_length]⟩
  rename_i partialCount
  have lt : (dword s 0).toNat < xs.length := by omega
  have less : (xs.drop (dword s 0).toNat).length < xs.length := by rw [List.length_drop]; omega
  have rem : Secure.Sending b (xs.drop (dword s 0).toNat) := by
    refine ⟨by rw [kb 12 (by decide),ka 12 (by decide),r.stream],?_,len,
      by rw [List.length_drop]; omega,by rw [kb 3 (by decide),ka 3 (by decide),r.failed],
      by rw [mem,r.verified]⟩
    rw [ptr,ka 15 (by decide)]
    exact (r.payload.drop lt).move (.same mem) (by rw [sp]; exact Nat.le_refl _)
  exact .inr ⟨b,ha.join hb,sp,rem,less⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
