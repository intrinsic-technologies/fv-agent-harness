import Harness.Proofs.HighLinesGuard
import Harness.Proofs.ServiceHttpLower

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
attribute [local instance] Transport.SiteScope.noFill
open Transport (ProtectedPath ProtectedWalk CertStep CertWalk SafeReturn)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u : X86.State σ} {d n r : Nat}

theorem divide32 (h : At s 0x230f) (zero : dword s 2 = 0) (pos : 0 < (dword s 14).toNat) :
    ∃ t, ProtectedPath s t 0x2312 ∧ Keep s t [0,2] ∧
      (dword t 0).toNat = (dword s 0).toNat / (dword s 14).toNat := by
  have numerator : (dword s 2 ++ dword s 0).toNat = (dword s 0).toNat := by
    rw [zero,toNat_append_eq]
    simp
  have bound := Nat.lt_of_le_of_lt (Nat.div_le_self (dword s 0).toNat (dword s 14).toNat)
    (dword s 0).isLt
  have valid : DivDefined (dword s 2 ++ dword s 0) (dword s 14) := by
    refine ⟨?_,by rw [numerator]; exact bound⟩
    intro e; rw [e] at pos; exact Nat.lt_irrefl 0 pos
  obtain ⟨t,step,ready,e,m⟩ := Ops.advance (i := op230f h.wide)
    (pinned230f h.wide) h.mapped h.ready ⟨h.ip,valid⟩
  have eax : gpr t 0 =
      (divResult (dword s 2 ++ dword s 0) (dword s 14)).1.setWidth 64 := e.writes.2
  have next : t.RIP = pcAt 0x2312 := e.rip
  have edge := CertStep.ofStep h (op230f h.wide) ⟨h.ip,valid⟩
    (pinned230f h.wide) (by decide) (by rw [next]; decide) step
  refine ⟨t,(ProtectedPath.start h).next edge ready next m,?_,?_⟩
  · intro j off
    exact e.agrees.agree (.reg j) (by
      change _ ∉ [Component.reg 2,.reg 0,.flags,.rip]
      simp at off ⊢; exact ⟨off.2,off.1⟩) rfl
  · rw [dword,eax,low32,divResult,numerator,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]

theorem threshold (h : At s 0x2306) (pos : 0 < (dword s 14).toNat)
    (sz : (dword s 6).toNat ≤ bodyMax) :
    ∃ t, ProtectedPath s t 0x2312 ∧ Keep s t [0,2] ∧
      (dword t 0).toNat = (bodyMax - (dword s 6).toNat) / (dword s 14).toNat := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op2306 h.wide) 0x230b 0
    0x400000 (pinned2306 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op230b h.wide) 0x230d 0
    ((dword a 0 - dword a 6).setWidth 64) (pinned230b h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op230d h.wide) 0x230f 2
    ((dword b 2 ^^^ dword b 2).setWidth 64) (pinned230d h.wide) pb.ip rfl rfl
  have k : Keep s c [0,2] := by
    intro j off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [gc,gb,ga]; simp only [setReg,ite_eq_right off.1,ite_eq_right off.2]
  have p := k.dword 14 (by decide)
  have num : (dword c 0).toNat = bodyMax - (dword s 6).toNat := by
    have sub : dword c 0 = dword a 0 - dword a 6 := by
      rw [dword,gc,gb]; exact low32 _
    have start : dword a 0 = 0x400000 := by rw [dword,ga]; rfl
    have val : dword a 6 = dword s 6 := by rw [dword,ga]; rfl
    rw [sub,start,val,BitVec.toNat_sub_of_le (by exact sz)]
    rfl
  obtain ⟨t,pt,kt,result⟩ := divide32 pc.toAt
    (by rw [dword,gc,BitVec.xor_self]; rfl) (by rw [p]; exact pos)
  rw [num,p] at result
  exact ⟨t,pc.join pt,fun j off => (kt _ off).trans (k j off),result⟩

variable [DataModel σ]

theorem limitGuard (h : At s 0x2306) (pos : 0 < r) (radix : (dword s 14).toNat = r)
    (value : (dword s 7).toNat = n) (digit : (dword s 6).toNat = d) (small : d ≤ bodyMax) :
    ∃ t, ProtectedPath s t (if n > (bodyMax - d) / r then 0x2339 else 0x2316) ∧ Keep s t [0,2] := by
  obtain ⟨a,pa,ka,test⟩ := threshold h (by rw [radix]; exact pos) (by rw [digit]; exact small)
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op2312 h.wide) 0x2314
    (pinned2312 h.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op2314 h.wide) 0x2339 0x2316 7
    (pinned2314 h.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (dword a 7) (dword a 0) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq,
    ka.dword 7 (by decide),value,test,radix,digit] at pt
  refine ⟨t,?_,by intro j off; rw [gt,gb,ka j off]⟩
  by_cases ok : n ≤ (bodyMax - d) / r
  · rw [decide_eq_true ok] at pt
    rw [ite_eq_right (Nat.not_lt_of_le ok)]
    exact pt
  · rw [decide_eq_false ok] at pt
    rw [ite_eq_left (Nat.lt_of_not_ge ok)]
    exact pt

omit [DataModel σ] in
theorem accumulate (h : At s 0x2316) (pos : 0 < r) (radix : (dword s 14).toNat = r)
    (value : (dword s 7).toNat = n) (digit : (dword s 6).toNat = d)
    (small : d ≤ bodyMax) (fits : n ≤ (bodyMax - d) / r) :
    ∃ t, ProtectedPath s t 0x231c ∧ Keep s t [6,7] ∧
      (dword t 6).toNat = n*r+d ∧ n*r+d ≤ bodyMax := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op2316 h.wide) 0x231a 7
    ((BitVec.ofInt 32 ((dword s 7).toInt * (dword s 14).toInt)).setWidth 64)
    (pinned2316 h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op231a h.wide) 0x231c 6
    ((dword a 6 + dword a 7).setWidth 64) (pinned231a h.wide) pa.ip rfl rfl
  rw [ofInt_toInt_mul] at ga
  have upper := (Nat.le_div_iff_mul_le pos).mp fits
  have bound : n*r+d ≤ bodyMax := by omega
  have product : dword a 7 = dword s 7 * dword s 14 := by rw [dword,ga]; exact low32 _
  have keep : dword a 6 = dword s 6 := by rw [dword,ga]; rfl
  have total : dword t 6 = dword a 6 + dword a 7 := by rw [dword,gt]; exact low32 _
  refine ⟨t,pt,?_,?_,bound⟩
  · intro j off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [gt,ga]; simp only [setReg,ite_eq_right off.1,ite_eq_right off.2]
  · rw [total,keep,product,BitVec.toNat_add,BitVec.toNat_mul,value,radix,digit]
    unfold bodyMax at bound
    rw [Nat.mod_eq_of_lt (by omega : n*r < 2^32),Nat.mod_eq_of_lt (by omega)]
    omega

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
