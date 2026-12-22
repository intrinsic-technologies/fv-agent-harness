import Harness.Proofs.ProcessTransportBufferGuestPut

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu ServiceElf.Transport
open Launch.Machine (pushFrameStep textEnd srcEnd)
open ToolsArgs (CStringAt)

attribute [local instance] SiteScope.noFill

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u root origin : X86.State σ} {i j n : Nat} {ra v d base used cap src : Word}
    {xs : Bytes} {vs : List Word}

private theorem x1f3 [DataModel σ] (h : LocalCursor strCode origin s 0x1f3) (rd : DataReadable s (gpr s 6 + (gpr s 2 <<< 0) + 1) 1) :
    ∃ t, LocalCursor strCode origin t 0x1f8 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 6 + (gpr s 2 <<< 0) + 1) 8 == 0) := by
  obtain ⟨t,go,e⟩ := localExec h 0x1f8
    (cmp_m8_imm8_effect_step_data 0x1000001f3 (.sib 6 (some 2) 0 (.d8 0x1)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000001f3 (.sib 6 (some 2) 0 (.d8 0x1)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 6 + (gpr s 2 <<< 0) + 1) 8) 0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x1f8 (h : LocalCursor strCode origin s 0x1f8) :
    ∃ t, LocalCursor strCode origin t 0x1fc ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 + 1) ∧
      cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := localExec h 0x1fc
    (lea_r64_effect_step 0x1000001f8 0x48 (by decide) 2 (.base 2 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000001f8 0x48 (by decide) 2 (.base 2 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 2) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem x1fc [DataModel σ] (h : LocalCursor strCode origin s 0x1fc) :
    ∃ t, LocalCursor strCode origin t (if cond s 5 then 0x1f3 else 0x1fe) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := localExec h (if cond s 5 then 0x1f3 else 0x1fe)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000001fc) (jcc_rel8_effect_step 0x1000001fc 5 0xf5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000001fc) (jcc_rel8_effect_exact 0x1000001fc 5 0xf5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x1f3 else pcAt 0x1fe) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

variable [DataModel σ] {k : Nat}

theorem strLoop (p : Saved s 0x1f3 0 vs) (str : CStringAt s (bump (gpr s 6) k) xs)
    (idx : gpr s 2 + 1 = BitVec.ofNat 64 k) :
    ∃ t, Saved t 0x1fe 0 vs ∧ ProtectedWalk s t ∧ t.external = s.external ∧
      Keep s t [2] ∧ gpr t 2 = BitVec.ofNat 64 (k+xs.length) := by
  induction xs generalizing k s
  all_goals
    have addr : gpr s 6 + (gpr s 2 <<< 0) + 1 = bump (gpr s 6) k + 0 := by
      rw [BitVec.shiftLeft_zero,BitVec.add_assoc,idx,bump]; exact (BitVec.add_zero _).symm
    obtain ⟨a,pa,ga,fa⟩ := x1f3 (LocalCursor.start (p.site strPin)) (by rw [addr]; exact (Ulib.cByte str).1)
    obtain ⟨b,pb,gb,fb⟩ := x1f8 pa
    obtain ⟨c,pc,gc⟩ := x1fc pb
    have kc : Keep s c [2] := by
      intro j hj; rw [gc,gb,ga,setReg,ite_eq_right (by simpa using hj)]
    have qc := p.readOnly pc.toCursor (kc 4 (by decide))
    have count : gpr c 2 = BitVec.ofNat 64 k := by rw [gc,gb,ga,idx]; rfl
    rw [fb,fa,addr,(Ulib.cByte str).2,Ulib.byteEq] at qc
    first
    | exact ⟨c,qc,pc.safe,pc.mem,kc,count⟩
    | rename_i b' ys ih
      have nz : b' ≠ 0 := fun e => str.clean (List.mem_cons.mpr (.inl e.symm))
      rw [List.headD_cons,decide_eq_false nz] at qc
      have next : CStringAt c (bump (gpr c 6) (k+1)) ys := by
        rw [kc 6 (by decide),bump_add]
        exact Ulib.cNext str pc.mem
      obtain ⟨u,qu,w,m,ku,v⟩ := ih qc next (by rw [count,BitVec.ofNat_add]; rfl)
      rw [List.length_cons,show k + (ys.length + 1) = k+1+ys.length by omega]
      exact ⟨u,qu,pc.safe.join w,m.trans pc.mem,fun j hj => (ku j hj).trans (kc j hj),v⟩

variable [StackModel σ] [Separate σ]

theorem strJump (h : Saved s 0x1e8 1 [ra]) (str : CStringAt s (gpr s 6) xs)
    (below : (gpr s 6).toNat + xs.length + 9 ≤ (stackPtr s).toNat) :
    ∃ t, Saved t 0x190 1 [ra] ∧ CertWalk s t ∧
      (srcEnd + 8 ≤ (stackPtr s).toNat → ProtectedWalk s t) ∧
      Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat ∧
      Keep s t [2] ∧ gpr t 2 = BitVec.ofNat 64 xs.length := by
  obtain ⟨a,push⟩ := ((savedAt h).site (pinned1e8 h.wide)).pushReg h.bank.room 0x1e9 5 1
    (op1e8 h.wide).step (op1e8 h.wide).writes rfl rfl rfl
  have pushCert := CertStep.ofStep (savedAt h) (op1e8 h.wide)
    ⟨h.rip,h.bank.room⟩ (pinned1e8 h.wide) (by decide) (by rw [push.rip]; decide) push.step
  obtain ⟨qa,da⟩ := pushFrameStep h push.step push.ready push.rip push.keep push.sp push.slot push.mem
  have store := Binary.store push.mem (Nat.le_trans h.bank.room.low MemoryLayout.limit_le)
  rw [← push.sp] at store
  have ch : Binary.Change s a (stackPtr a).toNat (stackPtr s).toNat :=
    store.expand (Nat.le_refl _) (Nat.le_of_eq (show (stackPtr a).toNat + 8 = _ from da.rsp))
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start (savedAt qa)).edit (op := op1e9 h.wide) 0x1ec 5
    (gpr a 4) (pinned1e9 h.wide) qa.rip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1ec h.wide) 0x1f3 2
    (-1#64) (pinned1ec h.wide) pb.ip rfl rfl
  have sp : stackPtr c = stackPtr a := by change gpr c 4 = _; rw [gc,gb]; rfl
  have qc : Saved c 0x1f3 0 [gpr s 5,ra] :=
    ⟨pc.mapped,h.wide,pc.ready,pc.ip,qa.bank.same sp pc.mem⟩
  have dist : (stackPtr a).toNat + 8 = (stackPtr s).toNat := da.rsp
  rw [show (stackPtr a).toNat = (stackPtr s).toNat-8 by omega] at ch
  have ch' := ch.then (Binary.Change.still pc.mem)
  have loc : gpr c 6 = gpr s 6 := by rw [gc,gb]; exact da.saved 6 (by decide)
  have term : CStringAt c (bump (gpr c 6) 0) xs := by
    rw [loc,bump_zero]
    exact ⟨str.src.move ch' (by simp only [List.length_append,List.length_singleton]; omega)
      (by have := (stackPtr s).isLt; omega),str.clean⟩
  obtain ⟨e,qe,we,me,ke,ve⟩ := strLoop qc term (by rw [gc]; change -1#64 + 1 = 0#64; decide)
  obtain ⟨f,qf,pop⟩ := restore qe 0x1ff 5 1 (pinned1fe h.wide)
    (op1fe h.wide).step (op1fe h.wide).writes rfl
  have popCert := CertStep.ofStep (savedAt qe) (op1fe h.wide)
    ⟨qe.rip,qe.bank.used.1⟩ (pinned1fe h.wide) (by decide) (by rw [qf.rip]; decide) pop.step
  obtain ⟨t,pt,gt,_⟩ := (ProtectedPath.start (savedAt qf)).plain (op := op1ff h.wide) 0x190
    (pinned1ff h.wide) qf.rip rfl rfl
  have st : stackPtr t = stackPtr s := by
    have se : stackPtr e = stackPtr c := ke 4 (by decide)
    have same : stackPtr t = stackPtr f := congrFun gt 4
    rw [same,pop.rsp,se,sp]; exact da.one
  have delta := ch'.then (Binary.Change.still (pt.mem.trans (pop.mem.trans me)))
  refine ⟨t,⟨pt.mapped,h.wide,pt.ready,pt.ip,h.bank.next st delta (Nat.le_refl _)⟩,
    (CertWalk.one pushCert).join (pc.walk.join (we.walk.join ((CertWalk.one popCert).join pt.walk))),
    ?_,delta,?_,
    by rw [gt,pop.keep 2 (by decide),ve,Nat.zero_add]⟩
  · intro high
    have save := arrive pushCert (ProtectedWrite.stack ch (by omega)) push.rip
    exact save.join (pc.safe.join (we.join ((readOnly popCert pop.mem qf.rip).join pt.safe)))
  intro j hj
  rw [gt]
  by_cases bp : j = 5
  · subst j; exact pop.set
  by_cases rsp : j = 4
  · subst j; rw [← gt]; exact st
  have ne : j ≠ 2 := by simpa using hj
  rw [pop.keep j (by simpa using And.intro rsp bp),ke j hj,gc,gb,setReg,ite_eq_right ne,
    setReg,ite_eq_right bp,da.saved j (by simpa using rsp)]

theorem buf_str (h : Saved s 0x1e8 1 [ra]) (target : ra.toNat < memoryLimit σ)
    (a : Space s d base used cap xs) (str : CStringAt s (gpr s 6) xs)
    (below : (gpr s 6).toNat + xs.length + 9 ≤ (stackPtr s).toNat) :
    SafeReturn ra → ∃ t, Appended s t ra d base used xs ∧ CertWalk s t ∧
      (srcEnd + 8 ≤ (stackPtr s).toNat → Ordinary ra → ProtectedWalk s t) := by
  intro safe
  obtain ⟨b,pb,wb,protect,ch,kb,len⟩ := strJump h str below
  have sp : stackPtr b = stackPtr s := kb 4 (by decide)
  have lo := a.lower
  have high := a.ranges.2.2.1
  have ab : Args b d base used cap xs := by
    refine ⟨a.move ch ((kb 7 (by decide)).trans a.ptr) (by omega) (by rw [sp]; exact lo),⟨?_,?_,?_⟩,?_⟩
    · rw [kb 6 (by decide)]
      have first : Binary.ByteSource s (gpr s 6) xs := by
        simpa only [List.take_left] using str.src.take xs.length
      exact first.move ch (by omega) (by have := (stackPtr s).isLt; omega)
    · rw [kb 6 (by decide)]; omega
    · rw [kb 6 (by decide),sp]; omega
    · have small := (stackPtr s).isLt
      rw [len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t,r,w,appendSafe⟩ := buf_put pb target ab safe
  obtain ⟨c,e,first,copy,len⟩ := r.patch
  rw [sp] at first
  refine ⟨t,?_,wb.join w,fun upper ordinary =>
    (protect upper).join (appendSafe (by rw [sp]; exact upper) ordinary)⟩
  refine ⟨wb.forget.join r.walk,r.ready,r.rip,by rw [r.rsp,sp],?_,⟨c,e,ch.then first,copy,len⟩,r.bytes,r.len⟩
  intro j hj
  exact (r.saved j hj).trans (kb j ((show ∀ r ∈ preserved, r ∉ ([2] : List Reg) by decide) j hj))

end JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified
