import Harness.Proofs.ProcessTransportAttempt
import Harness.Proofs.ProcessTransportProtectedSyscall
import Harness.Proofs.ProcessTransportProtectedStableStack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t : X86.State σ} {n : Nat} {vs : List Word}

theorem txArguments (p : At s 0x6e4) :
    ∃ t, DepthPath 0 s t 0x6ef ∧ gpr t 7 = 34 ∧ gpr t 6 = gpr s 15 ∧
      gpr t 2 = gpr s 14 ∧ Keep s t [2,6,7] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op6e4 p.wide) 0x6e9 7 34
    (pinned6e4 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op6e9 p.wide) 0x6ec 6 (gpr a 15)
    (pinned6e9 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op6ec p.wide) 0x6ef 2 (gpr b 14)
    (pinned6ec p.wide) pb.ip rfl rfl
  refine ⟨t,pt,by rw [gt,gb,ga]; rfl,by rw [gt,gb,ga]; rfl,by rw [gt,gb,ga]; rfl,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gb,ga]
  simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

variable [DataModel σ] {a b u : X86.State σ} {f : ByteArray}

theorem txResult (p : At s 0x6f4) :
    ∃ t, DepthPath 0 s t (if gpr s 0 = gpr s 14 then 0x722 else 0x6f9) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (DepthPath.start (top := 0) p).plain (op := op6f4 p.wide) 0x6f7
    (pinned6f4 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op6f7 p.wide) 0x722 0x6f9 4
    (pinned6f7 p.wide) pa.ip rfl rfl
  have flags : CoreTransfer.status a = cmpSpec (gpr s 0) (gpr s 14) := sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_4,flags,cmpSpec_ZF] at pt
  exact ⟨t,by simpa only [beq_iff_eq] using pt,gt.trans ga⟩

theorem retryGuard (p : At s 0x6f9) :
    ∃ t, DepthPath 0 s t (if (dword s 3).toNat < 1000000 then 0x701 else 0x709) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (DepthPath.start (top := 0) p).plain (op := op6f9 p.wide) 0x6ff
    (pinned6f9 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op6ff p.wide) 0x709 0x701 7
    (pinned6ff p.wide) pa.ip rfl rfl
  have flag : cond a 7 = !decide ((dword s 3).toNat ≤ 999999) := by
    have f : CoreTransfer.status a = cmpSpec (dword s 3) (999999 : BitVec 32) := sameFlags ea.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl
  rw [flag] at pt
  refine ⟨t,?_,gt.trans ga⟩
  by_cases more : (dword s 3).toNat < 1000000
  · rw [ite_eq_left more]
    rw [decide_eq_true (by omega : (dword s 3).toNat ≤ 999999)] at pt
    exact pt
  · rw [ite_eq_right more]
    rw [decide_eq_false (by omega : ¬ (dword s 3).toNat ≤ 999999)] at pt
    exact pt

theorem onEagain (p : At s 0x701) (lt : (dword s 3).toNat < 1000000) :
    ∃ t, DepthPath 0 s t (if gpr s 0 = -11 then 0x6d6 else 0x709) ∧
      (dword t 3).toNat = (dword s 3).toNat+1 ∧ Keep s t [3] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op701 p.wide) 0x703 3
    ((dword s 3 + 1).setWidth 64) (pinned701 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op703 p.wide) 0x707
    (pinned703 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op707 p.wide) 0x6d6 0x709 4
    (pinned707 p.wide) pb.ip rfl rfl
  have flag : CoreTransfer.status b = cmpSpec (gpr a 0) (-11 : Word) := sameFlags eb.flags
  have same : gpr a 0 = gpr s 0 := by rw [ga]; rfl
  rw [CoreTransfer.cond,condHolds_4,flag,cmpSpec_ZF,same] at pt
  refine ⟨t,by simpa only [beq_iff_eq] using pt,?_,?_⟩
  · have val : dword t 3 = dword s 3 + 1 := by
      unfold dword
      rw [gt,gb,ga]
      exact CoreTransfer.low32 _
    rw [val,BitVec.toNat_add]
    change ((dword s 3).toNat + 1) % 4294967296 = _
    omega
  · intro k free
    simp only [List.mem_singleton] at free
    rw [gt,gb,ga]
    simp only [setReg,free,ite_false]

theorem failedTx (p : At s 0x6f9) :
    ∃ t, DepthPath 0 s t (if (dword s 3).toNat < 1000000 ∧ gpr s 0 = -11
      then 0x6d6 else 0x709) ∧ Keep s t [3] ∧
      (gpr s 0 = -11 → (dword s 3).toNat < 1000000 →
        (dword t 3).toNat = (dword s 3).toNat + 1) := by
  obtain ⟨a,pa,ga⟩ := retryGuard p
  by_cases more : (dword s 3).toNat < 1000000
  · rw [ite_eq_left more] at pa
    have av : dword a 3 = dword s 3 := by unfold dword; rw [ga]
    obtain ⟨t,pt,val,kt⟩ := onEagain pa.toAt (by rw [av]; exact more)
    rw [ga] at pt
    rw [av] at val
    simp only [more,true_and]
    exact ⟨t,pa.join pt,fun k free => (kt k free).trans (congrFun ga k),fun _ _ => val⟩
  · rw [ite_eq_right more] at pa
    refine ⟨a,?_,fun k _ => congrFun ga k,fun _ lt => (more lt).elim⟩
    rw [ite_eq_right (fun h => more h.1)]
    exact pa

variable [StackModel σ] [Separate σ]

theorem txIssue (p : Fr s 0x6e4 (n+2) vs)
    (room : Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat) :
    ∃ t, Track (stackPtr s).toNat s t ∧ TxIssue s t n vs := by
  obtain ⟨a,pa,nr,buf,len,ka⟩ := txArguments ⟨p.mapped,p.ready,p.wide,p.rip⟩
  have sa : stackPtr a = stackPtr s := ka 4 (by decide)
  have qa : Fr a 0x6ef (n+2) vs := ⟨pa.mapped,p.wide,pa.ready,pa.ip,p.bank.same sa pa.mem⟩
  obtain ⟨b,eb⟩ := pa.toAt.call qa.bank.room 0xee6 0x6f4 0x7f2
    (pinned6ef p.wide) rfl rfl (by decide)
  obtain ⟨qb,db,cb⟩ := Clock.pushedFrame qa eb
  have hb : At b 0xee6 := ⟨qb.mapped,qb.ready,qb.wide,qb.rip⟩
  obtain ⟨c,ec⟩ := (hb.site (pinnedee6 p.wide)).pushReg qb.bank.room 0xee7 5 1
    (opee6 p.wide).step (opee6 p.wide).writes rfl rfl rfl
  obtain ⟨qc,dc,cc⟩ := Clock.pushedFrame qb ec
  obtain ⟨t,pt,num,arg₁,arg₂,bp,kt⟩ := protectedSyscallArgumentsDepth ⟨qc.mapped,qc.ready,qc.wide,qc.rip⟩
  have st : stackPtr t = stackPtr c := kt 4 (by decide)
  have rb : (stackPtr b).toNat+8 = (stackPtr a).toNat := db.rsp
  have rc : (stackPtr c).toNat+8 = (stackPtr b).toNat := dc.rsp
  rw [sa] at rb cb
  have call := CertStep.ofStep pa.toAt (op6ef p.wide) ⟨pa.ip,qa.bank.room⟩
    (pinned6ef p.wide) (by decide) (by rw [eb.rip]; decide) eb.step
  have push := CertStep.ofStep hb (opee6 p.wide) ⟨hb.ip,qb.bank.room⟩
    (pinnedee6 p.wide) (by decide) (by rw [ec.rip]; decide) ec.step
  have front := stablePush call eb (by rw [sa]; omega) (by decide)
  have save := stablePush push ec (by omega) (by decide)
  have path : Track (stackPtr s).toNat s t :=
    (Track.read pa (Nat.le_refl _)).join (((Track.push eb.step front).mono (Nat.le_of_eq (congrArg BitVec.toNat sa))).join
      (((Track.push ec.step save).mono (by omega)).join (Track.read pt (by omega))))
  refine ⟨t,path,CleanProtectedWalk.forgetWalk path.walk,?_,?_,?_,?_,
    bp.trans st.symm,by rw [st]; omega,?_,?_⟩
  · have bank := qc.bank.same st pt.mem
    rw [eb.keep 5 (by decide),ka 5 (by decide)] at bank
    exact ⟨pt.mapped,p.wide,pt.ready,pt.ip,bank⟩
  · rw [num,ec.keep 7 (by decide),eb.keep 7 (by decide),nr]
  · rw [arg₁,ec.keep 6 (by decide),eb.keep 6 (by decide),buf]
  · rw [arg₂,ec.keep 2 (by decide),eb.keep 2 (by decide),len]
  · intro j free
    have prop : ∀ r : Reg, r ∉ ([0,2,4,5,6,7] : List Reg) →
        r ∉ ([0,5,6,7] : List Reg) ∧ r ∉ ([4] : List Reg) ∧ r ∉ ([2,6,7] : List Reg) := by decide
    obtain ⟨t₀,b₀,a₀⟩ := prop j free
    rw [kt j t₀,ec.keep j b₀,eb.keep j b₀,ka j a₀]
  · exact ((Binary.Change.still pa.mem).then (cb.expand (by omega) (by omega))).then
      ((cc.expand (by omega) (by omega)).then (.still pt.mem))

theorem resumeTxIssueRead {env : Secure.Environment σ} (q : TxIssue s a n vs)
    (p : Fr s 0x6e4 (n+2) vs) (edge : env.syscall a b)
    (ready : ReadyToStep b) (ip : b.RIP = pcAt 0xef5)
    (sp : stackPtr b = stackPtr a) (saved : Kept a b)
    (memory : Binary.Change a b 0 0) :
    ∃ t, Track (stackPtr s).toNat b t ∧ StableWalk 0 b t ∧ TxBack env s a b t (n+2) vs := by
  have noWrite : Binary.Change a b (stackPtr s).toNat (stackPtr s).toNat :=
    ⟨memory.rights, fun x _ => memory.other x (.inr (Nat.zero_le _))⟩
  have mapped := q.frame.next noWrite (Nat.le_trans (by decide : Launch.Machine.textEnd ≤ Binary.floor)
    p.bank.free.low)
  have h : At b 0xef5 := ⟨mapped,ready,p.wide,ip⟩
  have frame : Fr b 0xef5 n (gpr s 5 :: pcAt 0x6f4 :: vs) :=
    ⟨mapped,p.wide,ready,ip,q.frame.bank.next sp memory (Nat.zero_le _)⟩
  obtain ⟨c,r,pc,pop⟩ := (h.site (pinnedef5 p.wide)).popReg frame.bank.used.1
    0xef6 5 1 (opef5 p.wide).step (opef5 p.wide).writes rfl rfl rfl
  have f := frame.pop r pc pop.mem pop.rsp
  have hc : At c 0xef6 := ⟨f.mapped,r,p.wide,pc⟩
  have limit : (stackTop c).toNat < memoryLimit σ := by
    rw [f.bank.top]
    exact Nat.lt_of_lt_of_le (by decide) p.wide
  obtain ⟨t,last⟩ := ret (hc.site (pinnedef6 p.wide)) f.bank.used.1 limit rfl rfl
  have first := CertStep.ofStep h (opef5 p.wide) ⟨h.ip,frame.bank.used.1⟩ (pinnedef5 p.wide)
    (by decide) (by rw [pc]; decide) pop.step
  have second := CertStep.ofStep hc (opef6 p.wide) ⟨⟨pc,f.bank.used.1⟩,limit⟩ (pinnedef6 p.wide)
    (by decide) (by rw [last.rip,f.bank.top]; decide) last.step
  have cert := CertWalk.cons first (.one second)
  have mixed : Mixed env a b [.syscall a b] :=
    .syscall q.frame.rip q.frame.ready q.frame.mapped pinnedef3 edge
  have depth := q.depth
  have st : stackPtr t = stackPtr s := by
    rw [last.rsp,pop.rsp,sp,BitVec.add_assoc]
    apply BitVec.eq_of_toNat_eq
    have := (stackPtr s).isLt
    change (stackPtr a + 16#64).toNat = _
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (16#64).toNat = 16 by rfl] <;> omega
  have delta := q.delta.then ((noWrite.expand (Nat.sub_le _ _) (Nat.le_refl _)).then
    (Binary.Change.still (last.mem.trans pop.mem)))
  have result := f.pop last.ready (last.rip.trans f.bank.top) last.mem last.rsp
  have pair := stableSyscallReturn (zone := SiteScope.noFill) first second pop.mem last.mem pc (last.rip.trans f.bank.top)
  have le := popBound pop.rsp
  have prot : Track (stackPtr s).toNat b t :=
    ⟨pair.1,pair.2.mono (Nat.zero_le _),
      .cons first.next (by rw [sp]; omega) (.one second.next (by rw [sp] at le; omega))⟩
  refine ⟨t,prot,pair.2,⟨result.mapped,p.wide,last.ready,result.rip,p.bank.next st delta (Nat.le_refl _)⟩,
    Mixed.prepend (CertWalk.forget (zone := SiteScope.all) q.path) (mixed.append cert.forget),
    CleanProtectedWalk.forgetWalk cert,?_,st,
    (last.keep 0 (by decide)).trans (pop.keep 0 (by decide)),delta⟩
  intro j hj
  by_cases eq : j = 5
  · subst j
    rw [last.keep 5 (by decide),pop.set,frame.bank.top]
  have other : ∀ k ∈ preserved, k ≠ 5 → k ∉ ([4] : List Reg) ∧
      k ∉ ([4,5] : List Reg) ∧ k ∉ ([0,2,4,5,6,7] : List Reg) := by decide
  obtain ⟨x,y,z⟩ := other j hj eq
  rw [last.keep j x,pop.keep j y,saved j hj,q.kept j z]

theorem resumeTxIssue {env : Secure.Environment σ} (q : TxIssue s a n vs)
    (p : Fr s 0x6e4 (n+2) vs) (edge : env.syscall a b)
    (ready : ReadyToStep b) (ip : b.RIP = pcAt 0xef5)
    (sp : stackPtr b = stackPtr a) (saved : Kept a b)
    (memory : Binary.Change a b 0 0) :
    ∃ t, Track (stackPtr s).toNat b t ∧ TxBack env s a b t (n+2) vs := by
  obtain ⟨t,rest,_,back⟩ := resumeTxIssueRead q p edge ready ip sp saved memory
  exact ⟨t,rest,back⟩

theorem attemptRead {env : Secure.Environment σ}
    (q : TxFrame s t 0x6e4 n vs f) (issue : TxIssue t a (n+6) [])
    (edge : env.syscall a b) (ready : ReadyToStep b) (ip : b.RIP = pcAt 0xef5)
    (sp : stackPtr b = stackPtr a) (saved : Kept a b) (memory : Binary.Change a b 0 0) :
    ∃ u, Track (stackPtr t).toNat b u ∧ StableWalk 0 b u ∧
      TxFrame s u (txTarget (gpr b 0) (gpr a 6) (dword t 3).toNat) n vs f ∧
      gpr u 0 = gpr b 0 ∧
      Binary.Change t u ((stackPtr t).toNat-64) (stackPtr t).toNat ∧
      (gpr b 0 ≠ gpr a 6 → gpr b 0 = -11 → (dword t 3).toNat < 1000000 →
        (dword u 3).toNat = (dword t 3).toNat + 1) := by
  obtain ⟨v,rest,still,r⟩ := resumeTxIssueRead issue q.frame edge ready ip sp saved memory
  have d : Binary.Change t v ((stackPtr t).toNat-64) (stackPtr t).toNat :=
    r.delta.expand (by omega) (Nat.le_refl _)
  have pv : At v 0x6f4 := ⟨r.frame.mapped,r.frame.ready,r.frame.wide,r.frame.rip⟩
  have cv := q.next pv r.sp (r.saved 5 (by decide)) (r.saved 15 (by decide))
    (r.saved 14 (by decide)) d
  obtain ⟨x,px,gx⟩ := txResult pv
  have len : gpr v 14 = gpr a 6 := (r.saved 14 (by decide)).trans issue.length.symm
  rw [r.result,len] at px
  have dx : Binary.Change t x ((stackPtr t).toNat-64) (stackPtr t).toNat :=
    d.then (.still px.mem)
  have ans : gpr x 0 = gpr b 0 := (congrFun gx 0).trans r.result
  unfold txTarget
  by_cases ok : gpr b 0 = gpr a 6
  · rw [ite_eq_left ok] at px ⊢
    exact ⟨x,rest.join (Track.read px (Nat.le_of_eq (congrArg BitVec.toNat r.sp))),
      still.join px.stable,cv.same (ordinaryPath px) gx,ans,dx,fun ne => False.elim (ne ok)⟩
  rw [ite_eq_right ok] at px ⊢
  have cx := cv.same (ordinaryPath px) gx
  have count : dword x 3 = dword t 3 := by unfold dword; rw [gx,r.saved 3 (by decide)]
  obtain ⟨u,pu,keep,inc⟩ := failedTx px.toAt
  rw [count,ans] at pu inc
  exact ⟨u,(rest.join (Track.read px (Nat.le_of_eq (congrArg BitVec.toNat r.sp)))).join (Track.read pu (Nat.le_of_eq (congrArg BitVec.toNat (px.sp.trans r.sp)))),
    (still.join px.stable).join pu.stable,
    cx.next pu.toAt (keep 4 (by decide)) (keep 5 (by decide)) (keep 15 (by decide))
      (keep 14 (by decide)) (.still pu.mem),
    (keep 0 (by decide)).trans ans,dx.then (.still pu.mem),fun _ => inc⟩

theorem attempt {env : Secure.Environment σ}
    (q : TxFrame s t 0x6e4 n vs f) (issue : TxIssue t a (n+6) [])
    (edge : env.syscall a b) (ready : ReadyToStep b) (ip : b.RIP = pcAt 0xef5)
    (sp : stackPtr b = stackPtr a) (saved : Kept a b) (memory : Binary.Change a b 0 0) :
    ∃ u, Track (stackPtr t).toNat b u ∧
      TxFrame s u (txTarget (gpr b 0) (gpr a 6) (dword t 3).toNat) n vs f ∧
      gpr u 0 = gpr b 0 ∧
      Binary.Change t u ((stackPtr t).toNat-64) (stackPtr t).toNat ∧
      (gpr b 0 ≠ gpr a 6 → gpr b 0 = -11 → (dword t 3).toNat < 1000000 →
        (dword u 3).toNat = (dword t 3).toNat + 1) := by
  obtain ⟨u,rest,_,result⟩ := attemptRead q issue edge ready ip sp saved memory
  exact ⟨u,rest,result⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
