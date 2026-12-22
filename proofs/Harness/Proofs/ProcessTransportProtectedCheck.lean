import Harness.Proofs.ProcessTransportProtectedAttempt
import Harness.Proofs.HighMainClockDepthReturn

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
    {s t root : X86.State σ} {f : ByteArray} {n : Nat} {vs : List Word}

theorem txStart (p : At s 0x6cd) :
    ∃ t, DepthPath 0 s t 0x6d6 ∧ Keep s t [3,15] ∧ gpr t 3 = 0 ∧ gpr t 15 = txf := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op6cd p.wide) 0x6cf 3
    ((dword s 3 ^^^ dword s 3).setWidth 64) (pinned6cd p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op6cf p.wide) 0x6d6 15 txf
    (pinned6cf p.wide) pa.ip rfl rfl
  refine ⟨t,pt,?_,by rw [gt,ga,BitVec.xor_self]; rfl,by rw [gt]; rfl⟩
  intro k free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  simp only [gt,ga,setReg,free.1,free.2,ite_false]

theorem txSuccess (p : At s 0x734) :
    ∃ t, DepthPath 0 s t 0x736 ∧ Keep s t [0] ∧ gpr t 0 = 0 := by
  obtain ⟨t,pt,gt⟩ := (DepthPath.start (top := 0) p).edit (op := op734 p.wide) 0x736 0
    ((dword s 0 ^^^ dword s 0).setWidth 64) (pinned734 p.wide) p.ip rfl rfl
  refine ⟨t,pt,?_,by rw [gt,BitVec.xor_self]; rfl⟩
  intro k free
  simp only [List.mem_singleton] at free
  simp only [gt,setReg,free,ite_false]

variable [DataModel σ]

theorem txCheck (p : At s 0x6d6) :
    ∃ t, DepthPath 0 s t (if octet s 3 &&& 63 = 0 then 0x6db else 0x6e4) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (DepthPath.start (top := 0) p).plain (op := op6d6 p.wide) 0x6d9
    (pinned6d6 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op6d9 p.wide) 0x6e4 0x6db 5
    (pinned6d9 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((octet s 3 &&& 63) == 0) := ea.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,z] at pt
  refine ⟨t,?_,gt.trans ga⟩
  by_cases hit : octet s 3 &&& 63 = 0
  · rw [ite_eq_left hit]
    rw [beq_iff_eq.mpr hit] at pt
    exact pt
  · rw [ite_eq_right hit]
    rw [beq_eq_false_iff_ne.mpr hit] at pt
    exact pt

theorem txDeadlineResult (p : At s 0x6e0) :
    ∃ t, DepthPath 0 s t (if dword s 0 = 0 then 0x751 else 0x6e4) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (DepthPath.start (top := 0) p).plain (op := op6e0 p.wide) 0x6e2
    (pinned6e0 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op6e2 p.wide) 0x751 0x6e4 4
    (pinned6e2 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := ea.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self] at pt
  exact ⟨t,by simpa only [beq_iff_eq] using pt,gt.trans ga⟩

theorem protectedLimitsDepth (p : At s 0x12b3) (access : GlobalAccess s) :
    ∃ t, DepthPath 0 s t 0x12d4 ∧ Keep s t [0,1,2] ∧
      gpr t 0 = if inTime (gpr s 0) (memLoad s.external deadlineAddr 64)
        (memLoad s.external finishByAddr 64) then 1 else 0 := by
  obtain ⟨a,pa,ga,ea⟩ := (DepthPath.start (top := 0) p).plain (op := op12b3 p.wide) 0x12b6
    (pinned12b3 p.wide) p.ip rfl rfl
  have fa : cond a 5 = !(gpr s 0 == 0) := by
    have z : (CoreTransfer.status a).ZF = ((gpr s 0 &&& gpr s 0) == 0) := ea.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op12b6 p.wide) 0x12b9 1
    (mergeGPR 8 (if cond a 5 then 1 else 0) (gpr a 1)) (pinned12b6 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := op12b9 p.wide) 0x12c0
    (pinned12b9 p.wide) ⟨pb.ip,(access.read (x := deadlineAddr) (n := 8) (by decide)).of_external_eq pb.mem⟩ rfl rfl
  have fc : cond c 2 = decide ((gpr s 0).toNat < (memLoad s.external deadlineAddr 64).toNat) := by
    have f : CoreTransfer.status c = cmpSpec (gpr b 0) (memLoad b.external deadlineAddr 64) :=
      sameFlags ec.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF,pb.mem,gb,ga]; rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op12c0 p.wide) 0x12c3 2
    (mergeGPR 8 (if cond c 2 then 1 else 0) (gpr c 2)) (pinned12c0 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op12c3 p.wide) 0x12ca
    (pinned12c3 p.wide) ⟨pd.ip,(access.read (x := finishByAddr) (n := 8) (by decide)).of_external_eq pd.mem⟩ rfl rfl
  have fe : cond e 2 = decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat) := by
    have f : CoreTransfer.status e = cmpSpec (gpr d 0) (memLoad d.external finishByAddr 64) :=
      sameFlags ee.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF,pd.mem,gd,gc,gb,ga]; rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op12ca p.wide) 0x12cd 0
    (mergeGPR 8 (if cond e 2 then 1 else 0) (gpr e 0)) (pinned12ca p.wide) pe.ip rfl rfl
  obtain ⟨g,pg,gg⟩ := pf.edit (op := op12cd p.wide) 0x12cf 0
    (mergeGPR 8 (octet f 0 &&& octet f 2) (gpr f 0)) (pinned12cd p.wide) pf.ip rfl rfl
  obtain ⟨l,pl,gl⟩ := pg.edit (op := op12cf p.wide) 0x12d1 0
    (mergeGPR 8 (octet g 0 &&& octet g 1) (gpr g 0)) (pinned12cf p.wide) pg.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pl.edit (op := op12d1 p.wide) 0x12d4 0
    ((octet l 0).setWidth 64) (pinned12d1 p.wide) pl.ip rfl rfl
  refine ⟨t,pt,?_,?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    simp only [gt,gl,gg,gf,ge,gd,gc,gb,ga,setReg,hj.1,hj.2.1,hj.2.2,ite_false]
  · simp +decide only [gt,gl,gg,gf,ge,gd,gc,gb,ga,octet,setReg,↓reduceIte,narrow,fe,fc,fa]
    exact timeBits _ _ _

theorem protectedLimits (p : At s 0x12b3) (access : GlobalAccess s) :
    ∃ t, StablePath 0 s t 0x12d4 ∧ Keep s t [0,1,2] ∧
      gpr t 0 = if inTime (gpr s 0) (memLoad s.external deadlineAddr 64)
        (memLoad s.external finishByAddr 64) then 1 else 0 := by
  obtain ⟨t,path,args⟩ := protectedLimitsDepth p access
  exact ⟨t,path.toStablePath,args⟩

private theorem returnToTx [StackModel σ]
    (p : Fr s 0x12b3 n (gpr root 5 :: pcAt 0x6e0 :: vs)) (access : GlobalAccess s)
    (kept : ∀ j ∈ preserved, j ≠ 5 → gpr s j = gpr root j) :
    ∃ t, Fr t 0x6e0 0 vs ∧ Track ((stackPtr s).toNat + 8) s t ∧ Kept root t ∧
      stackPtr t = stackPtr s + 8 + 8 ∧ t.external = s.external ∧
      gpr t 0 = if inTime (gpr s 0) (memLoad s.external deadlineAddr 64)
        (memLoad s.external finishByAddr 64) then 1 else 0 := by
  obtain ⟨b,pb,kb,ans⟩ := protectedLimitsDepth ⟨p.mapped,p.ready,p.wide,p.rip⟩ access
  have sp : stackPtr b = stackPtr s := kb 4 (by decide)
  have bank := p.bank.same sp pb.mem
  have fb : Fr b 0x12d4 n (gpr root 5 :: pcAt 0x6e0 :: vs) :=
    ⟨pb.mapped,p.wide,pb.ready,pb.ip,bank⟩
  obtain ⟨c,r,ip,pop⟩ := (pb.toAt.site (pinned12d4 p.wide)).popReg bank.used.1
    0x12d5 5 1 (op12d4 p.wide).step (op12d4 p.wide).writes rfl rfl rfl
  have popCut := CertStep.ofStep pb.toAt (op12d4 p.wide) ⟨pb.ip,bank.used.1⟩
    (pinned12d4 p.wide) (by decide) (by rw [ip]; decide) pop.step
  have pc := fb.pop r ip pop.mem pop.rsp
  have hc : At c 0x12d5 := ⟨pc.mapped,r,p.wide,ip⟩
  obtain ⟨t,last⟩ := ret (hc.site (pinned12d5 p.wide)) pc.bank.used.1
    (by rw [pc.bank.top]; exact Nat.lt_of_lt_of_le (by decide) p.wide) rfl rfl
  have retCut := CertStep.ofStep hc (op12d5 p.wide)
    ⟨⟨ip,pc.bank.used.1⟩,by rw [pc.bank.top]; exact Nat.lt_of_lt_of_le (by decide) p.wide⟩
    (pinned12d5 p.wide) (by decide) (by rw [last.rip,pc.bank.top]; decide) last.step
  have upper := popBound pop.rsp
  refine ⟨t,pc.pop last.ready (last.rip.trans pc.bank.top) last.mem last.rsp,
    (Track.read (top := (stackPtr s).toNat + 8) pb (by omega)).join
      ((trackReadStep (by rw [sp]; omega) popCut pop.mem ip).join
      (trackReadStep (by rw [sp] at upper; exact upper) retCut last.mem (last.rip.trans pc.bank.top))),?_,by rw [last.rsp,pop.rsp,sp]; rfl,
    last.mem.trans (pop.mem.trans pb.mem),by rw [last.keep 0 (by decide),pop.keep 0 (by decide),ans]⟩
  intro j hj
  rw [singleKept last.keep j hj]
  by_cases eq : j = 5
  · subst j; exact pop.set.trans bank.top
  have off : ∀ j ∈ preserved, j ≠ 5 → j ∉ ([4,5] : List Reg) ∧ j ∉ ([0,1,2] : List Reg) := by decide
  obtain ⟨x,y⟩ := off j hj eq
  rw [pop.keep j x,kb j y,kept j hj eq]

theorem txAvailable [StackModel σ] [Separate σ] (env : Secure.Environment σ)
    (p : Fr s 0x6db (n+8) vs) (access : GlobalAccess s)
    (room : Launch.Machine.srcEnd + 64 ≤ (stackPtr s).toNat) :
    ∃ x y a, Track (stackPtr s).toNat s a ∧ CertClockCall x y a 0x12b3 ∧
    Launch.Machine.srcEnd + 48 ≤ (stackPtr x).toNat ∧ (stackPtr x).toNat ≤ (stackPtr s).toNat ∧
    ∀ b value, env.syscall a b → Clock.Response a b value →
    ∃ t, Track (stackPtr s).toNat b t ∧ At t (if txAllowed s value then 0x6e4 else 0x751) ∧
      stackPtr t = stackPtr s ∧ Kept s t ∧ Binary.Change s t ((stackPtr s).toNat-64) (stackPtr s).toNat := by
  have h : At s 0x6db := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨v,enter⟩ := h.call p.bank.room 0x12aa 0x6e0 0xbca (pinned6db p.wide)
    rfl rfl (by decide)
  have startCut := CertStep.ofStep h (op6db p.wide) ⟨p.rip,p.bank.room⟩
    (pinned6db p.wide) (by decide) (by rw [enter.rip]; decide) enter.step
  obtain ⟨fv,dv,spill⟩ := Clock.pushedFrame p enter
  have depthV : (stackPtr v).toNat + 8 = (stackPtr s).toNat := dv.rsp
  have hv : At v 0x12aa := ⟨fv.mapped,fv.ready,p.wide,fv.rip⟩
  obtain ⟨u,save⟩ := (hv.site (pinned12aa p.wide)).pushReg fv.bank.room
    0x12ab 5 1 (op12aa p.wide).step (op12aa p.wide).writes rfl rfl rfl
  have saveCut := CertStep.ofStep hv (op12aa p.wide) ⟨hv.ip,fv.bank.room⟩
    (pinned12aa p.wide) (by decide) (by rw [save.rip]; decide) save.step
  obtain ⟨fu,_,_⟩ := Clock.pushedFrame fv save
  have hu : At u 0x12ab := ⟨fu.mapped,fu.ready,p.wide,fu.rip⟩
  obtain ⟨x,px,gx⟩ := (DepthPath.start (top := 0) hu).edit (op := op12ab p.wide) 0x12ae 5
    (gpr u 4) (pinned12ab p.wide) hu.ip rfl rfl
  have hx := startSaves fv save px.forget gx
  have depthX := hx.sp
  obtain ⟨y,call⟩ := hx.here.call hx.frame.bank.room 0x164 0x12b3 0xffffeeb1
    (pinned12ae p.wide) rfl rfl (by decide)
  have callCut := CertStep.ofStep hx.here (op12ae p.wide) ⟨hx.here.ip,hx.frame.bank.room⟩
    (pinned12ae p.wide) (by decide) (by rw [call.rip]; decide) call.step
  have low : Launch.Machine.srcEnd + 48 ≤ (stackPtr x).toNat := by omega
  obtain ⟨a,pending,front⟩ := HighMain.BootTime.callTypedDepth (zone := SiteScope.noFill) (n := n) hx.frame call callCut low
  have w1 := stablePush startCut enter (by omega) (by decide)
  have w2 := stablePush saveCut save (by omega) (by decide)
  refine ⟨x,y,a,(Track.push enter.step w1).join (((Track.push save.step w2).mono (by omega)).join
    ((Track.read px (by rw [← px.sp]; omega)).join ((Track.pair front).mono (by omega)))),pending,low,by omega,?_⟩
  intro b value edge response
  obtain ⟨c,back,rest⟩ := HighMain.BootTime.backTypedDepth (zone := SiteScope.noFill) (env := env) pending hx.frame edge response
  have delta : Binary.Change s c floor (stackPtr s).toNat :=
    ((dv.delta.then (hx.delta.expand hx.frame.bank.free.low (by omega))).then
      (back.delta.expand pending.room (by omega)))
  have narrow : Binary.Change s c ((stackPtr s).toNat-64) (stackPtr s).toNat :=
    ((spill.expand (by omega) (Nat.le_refl _)).then
      (hx.delta.expand (by omega) (by omega))).then
      (back.delta.expand (by omega) (by omega))
  have kept : ∀ j ∈ preserved, j ≠ 5 → gpr c j = gpr v j := by
    intro j hj ne
    rw [back.saved j hj,hx.keep j ((show ∀ i ∈ preserved, i ≠ 5 →
      i ∉ ([4,5] : List Reg) by decide) j hj ne)]
  obtain ⟨d,fd,wd,kd,sd,md,answer⟩ := returnToTx back.frame (access.keep delta) kept
  rw [back.answer,Secure.loadBelow (x := Secure.deadlineAddr) (n := 64) delta (by decide) (by decide),
    Secure.loadBelow (x := Secure.finishByAddr) (n := 64) delta (by decide) (by decide)] at answer
  obtain ⟨t,pt,gt⟩ := txDeadlineResult ⟨fd.mapped,fd.ready,fd.wide,fd.rip⟩
  have out : At t (if txAllowed s value then 0x6e4 else 0x751) := by
    rw [dword,answer] at pt
    unfold txAllowed
    cases ok : inTime value.ns (memLoad s.external Secure.deadlineAddr 64)
      (memLoad s.external Secure.finishByAddr 64) <;> rw [ok] at pt <;> exact pt.toAt
  have sp : stackPtr x = stackPtr u := by change gpr x 4 = _; rw [gx]; rfl
  have endSp : stackPtr t = stackPtr s := by
    rw [show stackPtr t = stackPtr d from congrFun gt 4,sd,back.sp,sp,save.sp,
      pushAddr,BitVec.sub_add_cancel,enter.sp,pushAddr,BitVec.sub_add_cancel]
  exact ⟨t,((Track.pair rest).mono (by omega)).join ((wd.mono (by rw [back.sp]; omega)).join
    (Track.read pt (Nat.le_of_eq (congrArg BitVec.toNat (pt.sp.symm.trans endSp))))),out,endSp,
    thenKept (singleKept enter.keep) (fun j hj => (congrFun gt j).trans (kd j hj)),
    narrow.then (.still (pt.mem.trans md))⟩

theorem checkFrame [StackModel σ] [Separate σ] (env : Secure.Environment σ)
    (q : TxFrame s t 0x6d6 n vs f)
    (room : Launch.Machine.srcEnd + 152 ≤ (stackPtr s).toNat) :
    (∃ u, Track (stackPtr s).toNat t u ∧ u.external = t.external ∧ TxFrame s u 0x6e4 n vs f) ∨
    (∃ x y a, Track (stackPtr s).toNat t a ∧ CertClockCall x y a 0x12b3 ∧
      Launch.Machine.srcEnd + 48 ≤ (stackPtr x).toNat ∧ (stackPtr x).toNat ≤ (stackPtr s).toNat ∧
      ∀ b value, env.syscall a b → Clock.Response a b value →
      ∃ u, Track (stackPtr s).toNat b u ∧ TxFrame s u (if txAllowed t value then 0x6e4 else 0x751) n vs f ∧
        Binary.Change t u ((stackPtr t).toNat-64) (stackPtr t).toNat) := by
  obtain ⟨v,pv,regs⟩ := txCheck q.here
  by_cases sample : octet t 3 &&& 63 = 0
  · right
    rw [ite_eq_left sample] at pv
    have cv := q.same (ordinaryPath pv) regs
    obtain ⟨x,y,a,path,request,low,upper,reply⟩ :=
      txAvailable env cv.frame cv.access (by have := cv.sp; omega)
    have depth := cv.sp
    refine ⟨x,y,a,(Track.read pv (by rw [← pv.sp]; omega)).join (path.mono (by omega)),request,low,by omega,?_⟩
    intro b value edge response
    obtain ⟨u,path',pu,sp,kept,d⟩ := reply b value edge response
    have eq : txAllowed v value = txAllowed t value := by unfold txAllowed; rw [pv.mem]
    rw [eq] at pu
    have sv : stackPtr v = stackPtr t := congrFun regs 4
    refine ⟨u,path'.mono (by omega),cv.next pu sp (kept 5 (by decide)) (kept 15 (by decide))
      (kept 14 (by decide)) d,?_⟩
    rw [sv] at d
    exact (Binary.Change.still pv.mem).then d
  · rw [ite_eq_right sample] at pv
    exact .inl ⟨v,Track.read pv (by have := q.sp; omega),pv.mem,q.same (ordinaryPath pv) regs⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
