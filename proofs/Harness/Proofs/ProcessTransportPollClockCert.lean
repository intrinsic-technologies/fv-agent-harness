import Harness.Proofs.ProcessTransportPollClock
import Harness.Proofs.ProcessTransportCursorWalk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
local notation "Fr" => Launch.Machine.Frame

variable [zone : SiteScope]
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t a b u : X86.State σ} {i j n : Nat} {vs : List Word}
    {env : Environment σ} {value : Clock.Reading}

namespace ClockCode
open Clock

variable {ra v : Word} [StackModel σ] [Separate σ]

omit [DataModel σ] [StackModel σ] [Separate σ] in
theorem toBuf (p : At s 0x165) :
    ∃ t, CertPath s t 0x170 ∧ stackPtr t = stackPtr s - 16 ∧
      gpr t 7 = stackPtr t ∧ gpr t 5 = stackPtr s ∧ Keep s t [4,5,7] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op165 p.wide) 0x168 5 (gpr s 4)
    (pinned165 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op168 p.wide) 0x16c 4 (gpr a 4 - 16)
    (pinned168 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op16c p.wide) 0x170 7 (gpr b 5 + (-16#64))
    (pinned16c p.wide) pb.ip rfl rfl
  refine ⟨t,pt,?_,?_,?_,?_⟩
  · change gpr t 4 = gpr s 4 - 16
    rw [gt,gb,ga]; rfl
  · change gpr t 7 = gpr t 4
    rw [gt,gb,ga]
    change gpr s 4 + (-16#64) = gpr s 4 - 16
    rw [BitVec.sub_eq_add_neg]; rfl
  · rw [gt,gb,ga]; rfl
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

omit [DataModel σ] [StackModel σ] [Separate σ] in
theorem toNumber (p : At s 0x269) :
    ∃ t, CertPath s t 0x279 ∧ stackPtr t = stackPtr s ∧
      gpr t 0 = 32 ∧ gpr t 7 = 1 ∧ gpr t 6 = gpr s 7 ∧ Keep s t [5,6,7,0] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op269 p.wide) 0x26c 5 (gpr s 4)
    (pinned269 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op26c p.wide) 0x26f 6 (gpr a 7)
    (pinned26c p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op26f p.wide) 0x274 7 1
    (pinned26f p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op274 p.wide) 0x279 0 32
    (pinned274 p.wide) pc.ip rfl rfl
  refine ⟨t,pt,?_,by rw [gt]; rfl,by rw [gt,gc]; rfl,by rw [gt,gc,gb,ga]; rfl,?_⟩
  · change gpr t 4 = _
    rw [gt,gc,gb,ga]; rfl
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2.1,free.2.2.2,ite_false]

theorem toRequest (p : Fr s 0x164 5 [ra]) : ∃ t, CertWalk s t ∧ Request s t ra := by
  have h : At s 0x164 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,ea⟩ := (h.site (pinned164 p.wide)).pushReg p.bank.room 0x165 5 1
    (op164 p.wide).step (op164 p.wide).writes rfl rfl rfl
  obtain ⟨qa,da,ca⟩ := pushedFrame p ea
  obtain ⟨b,pb,sb,ptr,bp,kb⟩ := toBuf ⟨qa.mapped,qa.ready,qa.wide,qa.rip⟩
  obtain ⟨x,y,bank⟩ := reserve16 (n := 2) qa.bank sb pb.mem
  have qb : Fr b 0x170 2 [x,y,gpr s 5,ra] := ⟨pb.mapped,p.wide,pb.ready,pb.ip,bank⟩
  obtain ⟨c,ec⟩ := pb.toAt.call qb.bank.room 0x268 0x175 0xf3
    (pinned170 p.wide) rfl rfl (by decide)
  obtain ⟨qc,dc,cc⟩ := pushedFrame qb ec
  have hc : At c 0x268 := ⟨qc.mapped,qc.ready,qc.wide,qc.rip⟩
  obtain ⟨d,ed⟩ := (hc.site (pinned268 p.wide)).pushReg qc.bank.room 0x269 5 1
    (op268 p.wide).step (op268 p.wide).writes rfl rfl rfl
  obtain ⟨qd,dd,cd⟩ := pushedFrame qc ed
  obtain ⟨t,pt,st,nr,clk,ts,kt⟩ := toNumber ⟨qd.mapped,qd.ready,qd.wide,qd.rip⟩
  have ab : stackPtr b + 8 + 8 = stackPtr a := by
    rw [sb,BitVec.add_assoc]; exact BitVec.sub_add_cancel _ _
  have arg : gpr t 6 = stackPtr b := by
    rw [ts,ed.keep 7 (by decide),ec.keep 7 (by decide),ptr]
  have r₁ : (stackPtr a).toNat + 8 = (stackPtr s).toNat := da.rsp
  have r₂ : (stackPtr b).toNat + 16 = (stackPtr a).toNat := by
    have low : 0x100300000 + 8 ≤ (stackPtr a).toNat := qa.bank.free.1
    rw [sb,BitVec.toNat_sub_of_le (by change 16 ≤ (stackPtr a).toNat; omega)]
    change (stackPtr a).toNat - 16 + 16 = _
    omega
  have r₃ : (stackPtr c).toNat + 8 = (stackPtr b).toNat := dc.rsp
  have r₄ : (stackPtr d).toNat + 8 = (stackPtr c).toNat := dd.rsp
  have e₁ := CertStep.ofStep h (op164 p.wide) ⟨h.ip,p.bank.room⟩ (pinned164 p.wide)
    (by decide) (by rw [ea.rip]; decide) ea.step
  have e₂ := CertStep.ofStep pb.toAt (op170 p.wide) ⟨pb.ip,qb.bank.room⟩ (pinned170 p.wide)
    (by decide) (by rw [ec.rip]; decide) ec.step
  have e₃ := CertStep.ofStep hc (op268 p.wide) ⟨hc.ip,qc.bank.room⟩ (pinned268 p.wide)
    (by decide) (by rw [ed.rip]; decide) ed.step
  have path := CertWalk.cons e₁ (pb.walk.join (.cons e₂ (.cons e₃ pt.walk)))
  refine ⟨t,path,path.forget,pt.toAt,
    nr,clk,by rw [arg,st,dd.one,dc.one],by rw [st,dd.one,dc.one,ab,da.one],
    by rw [st]; omega,⟨x,y,?_⟩,?_,?_,?_,?_⟩
  · have bank' := qd.bank.same st pt.mem
    rw [ec.keep 5 (by decide),bp,ea.sp] at bank'
    exact bank'
  · intro j hj ne
    have prop : ∀ r ∈ preserved, r ≠ 5 →
        r ∉ ([5,6,7,0] : List Reg) ∧ r ∉ ([4,5,7] : List Reg) ∧ r ∉ ([4] : List Reg) := by decide
    obtain ⟨t₀,b₀,a₀⟩ := prop j hj ne
    rw [kt j t₀,ed.keep j a₀,ec.keep j a₀,kb j b₀,ea.keep j a₀]
  · exact (((ca.expand (by omega) (Nat.le_refl _)).then (.still pb.mem)).then
      (cc.expand (by omega) (by omega))).then ((cd.expand (by omega) (by omega)).then (.still pt.mem))
  · rw [arg,sb,show stackPtr a - 16 = stackPtr a - 8 - 8 by rw [BitVec.sub_sub]; rfl]
    exact (Binary.Change.still (lo := 0) (hi := 0) pt.mem).write
      (cd.write (cc.write (qa.bank.free.2.2.2.2.1.of_external_eq pb.mem)))
  · rw [arg,sb,show stackPtr a - 16 = stackPtr a - 8 - 8 by rw [BitVec.sub_sub]; rfl,
      BitVec.sub_add_cancel]
    exact (Binary.Change.still (lo := 0) (hi := 0) pt.mem).write
      (cd.write (cc.write (qa.bank.free.2.1.of_external_eq pb.mem)))

omit [Separate σ] in
theorem valueOf (h : At s 0x175) (bp : gpr s 5 = stackPtr s + 8 + 8)
    (first : DataReadable s (stackPtr s) 8) (second : DataReadable s (stackPtr s + 8) 8)
    (sample : Sampled (stackPtr s) s value) :
    ∃ t, CertPath s t 0x18a ∧ gpr t 0 = value.ns ∧ Keep s t [0] := by
  obtain ⟨a,pa,ga,fa⟩ := (CertPath.start h).plain (op := op175 h.wide) 0x178
    (pinned175 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op178 h.wide) 0x188 0x17a 8
    (pinned178 h.wide) pa.ip rfl rfl
  have f : (CoreTransfer.status a).SF = (gpr s 0 &&& gpr s 0).msb :=
    fa.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,f,BitVec.and_self] at pb
  cases value with
  | error =>
    change (gpr s 0).msb = true at sample
    rw [ite_eq_left sample] at pb
    obtain ⟨t,pt,gt⟩ := pb.edit (op := op188 h.wide) 0x18a 0
      ((dword b 0 ^^^ dword b 0).setWidth 64) (pinned188 h.wide) pb.ip rfl rfl
    rw [BitVec.xor_self] at gt
    refine ⟨t,pt,by rw [gt]; rfl,?_⟩
    intro j free
    rw [gt,gb,ga,setReg,ite_eq_right (by simpa using free)]
  | sample sec nsec =>
    obtain ⟨ok,x,y⟩ := sample
    rw [ok,ite_eq_right (by decide)] at pb
    have ptr : gpr b 5 + (-16#64) = stackPtr s := by
      rw [gb,ga,bp,BitVec.add_assoc,BitVec.add_assoc,
        show (8 : Word) + (8 + (-16#64)) = 0#64 by decide,BitVec.add_zero]
    obtain ⟨c,pc,gc⟩ := pb.edit (op := op17a h.wide) 0x182 0
      (BitVec.ofInt 64 ((memLoad b.external (gpr b 5 + (-16#64)) 64).toInt * 1000000000))
      (pinned17a h.wide) ⟨pb.ip,by change DataReadable b (gpr b 5 + (-16#64)) 8; rw [ptr]; exact first.of_external_eq pb.mem⟩ rfl rfl
    have later : gpr c 5 + (-8#64) = stackPtr s+8 := by
      rw [gc,gb,ga]
      change gpr s 5 + (-8#64) = _
      rw [bp,BitVec.add_assoc,show (8 : Word) + (-8#64) = 0#64 by decide,BitVec.add_zero]
    obtain ⟨d,pd,gd⟩ := pc.edit (op := op182 h.wide) 0x186 0
      (gpr c 0 + memLoad c.external (gpr c 5 + (-8#64)) 64)
      (pinned182 h.wide) ⟨pc.ip,by change DataReadable c (gpr c 5 + (-8#64)) 8; rw [later]; exact second.of_external_eq pc.mem⟩ rfl rfl
    obtain ⟨t,pt,gt,_⟩ := pd.plain (op := op186 h.wide) 0x18a
      (pinned186 h.wide) pd.ip rfl rfl
    rw [pb.mem,ptr,x,BitVec.ofInt_mul,BitVec.ofInt_toInt,
      show BitVec.ofInt 64 1000000000 = 1000000000 from BitVec.ofInt_ofNat 64 1000000000] at gc
    rw [pc.mem,later,y] at gd
    refine ⟨t,pt,by rw [gt,gd,gc]; simp only [setReg, ite_true]; rfl,?_⟩
    intro j free
    have ne : j ≠ 0 := by simpa using free
    rw [gt,gd,gc,gb,ga]; simp only [setReg,ne,ite_false]

omit [Separate σ] in
theorem fromStub (p : Fr s 0x27b 0 (v :: pcAt 0x175 :: vs)) :
    ∃ t, Fr t 0x175 0 vs ∧ CertWalk s t ∧ t.external = s.external ∧
      stackPtr t = stackPtr s + 8 + 8 ∧ gpr t 5 = v ∧ Keep s t [4,5] := by
  have h : At s 0x27b := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,r,ip,pop⟩ := (h.site (pinned27b p.wide)).popReg p.bank.used.1
    0x27c 5 1 (op27b p.wide).step (op27b p.wide).writes rfl rfl rfl
  have q := p.pop r ip pop.mem pop.rsp
  have ha : At a 0x27c := ⟨q.mapped,r,q.wide,ip⟩
  obtain ⟨t,last⟩ := ret (ha.site (pinned27c p.wide)) q.bank.used.1
    (by rw [q.bank.top]; exact Nat.lt_of_lt_of_le (by decide) p.wide) rfl rfl
  have e₁ := CertStep.ofStep h (op27b p.wide) ⟨h.ip,p.bank.used.1⟩ (pinned27b p.wide)
    (by decide) (by rw [ip]; decide) pop.step
  have e₂ := CertStep.ofStep ha (op27c p.wide)
    ⟨⟨ha.ip,q.bank.used.1⟩,by rw [q.bank.top]; exact Nat.lt_of_lt_of_le (by decide) p.wide⟩
    (pinned27c p.wide) (by decide) (by rw [last.rip,q.bank.top]; decide) last.step
  refine ⟨t,q.pop last.ready (last.rip.trans q.bank.top) last.mem last.rsp,
    CertWalk.cons e₁ (.one e₂),last.mem.trans pop.mem,
    by rw [last.rsp,pop.rsp]; rfl,by rw [last.keep 5 (by decide),pop.set,p.bank.top],?_⟩
  intro j hj
  exact (last.keep j (by simp at hj; simp [hj.1])).trans (pop.keep j hj)

omit [Separate σ] in
theorem toCaller (p : Fr s 0x175 0 (v :: ra :: vs)) {bp addr : Word}
    (tail : vs = [bp,addr]) (limit : addr.toNat < memoryLimit σ)
    (safe : SafeReturn addr)
    (ptr : gpr s 5 = stackPtr s + 8 + 8) (sample : Sampled (stackPtr s) s value) :
    ∃ t, CertWalk s t ∧ ReadyToStep t ∧ t.RIP = addr ∧
      stackPtr t = stackPtr s + 8 + 8 + 8 + 8 ∧ t.external = s.external ∧
      gpr t 5 = bp ∧ gpr t 0 = value.ns ∧ Keep s t [0,4,5] := by
  subst vs
  have h : At s 0x175 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,va,ka⟩ := valueOf h ptr p.bank.used.1 p.bank.used.2.2.1 sample
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op18a p.wide) 0x18e 4
    (gpr a 4 + 16) (pinned18a p.wide) pa.ip rfl rfl
  have sp : stackPtr b = stackPtr s + 8 + 8 := by
    change gpr b 4 = _
    rw [gb]
    change gpr a 4 + 16 = _
    rw [ka 4 (by decide),BitVec.add_assoc]; rfl
  have upper : Upper b (stackPtr b) [bp,addr] := by
    rw [sp]
    exact Upper.move p.bank.used.2.2.2.2 (.still (lo := 0) pb.mem) (Nat.zero_le _)
  obtain ⟨c,r,ip,pop⟩ := (pb.toAt.site (pinned18e p.wide)).popReg upper.1
    0x18f 5 1 (op18e p.wide).step (op18e p.wide).writes rfl rfl rfl
  have e₁ := CertStep.ofStep pb.toAt (op18e p.wide)
    ⟨pb.ip,upper.1⟩ (pinned18e p.wide) (by decide) (by rw [ip]; decide) pop.step
  have pc := pb.next e₁ r ip pop.mem
  have up : Upper c (stackPtr c) [addr] := by
    rw [pop.rsp]
    exact Upper.move upper.2.2 (.still (lo := 0) pop.mem) (Nat.zero_le _)
  have top : stackTop c = addr := up.2.1
  obtain ⟨t,last⟩ := ret (pc.toAt.site (pinned18f p.wide)) up.1
    (by rw [top]; exact limit) rfl rfl
  have e₂ := CertStep.ofStep pc.toAt (op18f p.wide)
    ⟨⟨pc.ip,up.1⟩,by rw [top]; exact limit⟩ (pinned18f p.wide) (by decide)
    (by rw [last.rip,top]; exact safe.edge 0x18f) last.step
  refine ⟨t,pc.walk.join (.one e₂),last.ready,last.rip.trans top,
    by rw [last.rsp,pop.rsp,sp]; rfl,last.mem.trans pc.mem,
    (last.keep 5 (by decide)).trans (pop.set.trans upper.2.1),
    by rw [last.keep 0 (by decide),pop.keep 0 (by decide),gb]; exact va,?_⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  rw [last.keep j (by simpa using hj.2.1),pop.keep j (by simpa using hj.2),gb,
    setReg,ite_eq_right hj.2.1,ka j (by simpa using hj.1)]

end ClockCode

structure CertClockCall (s t a : X86.State σ) (j : Nat) : Prop extends ClockCall s t a j where
  cert : CertWalk s a

structure CertClockBack (env : Environment σ) (s a b u : X86.State σ)
    (j n : Nat) (vs : List Word) (value : Clock.Reading) : Prop
    extends ClockBack env s a b u j n vs value where
  cert : CertWalk b u

variable [StackModel σ] [Separate σ]

theorem certClockCall (p : Fr s i (n+6) vs) (call : Pushed s t 0x164 (pcAt j))
    (cert : CertStep s t) :
    ∃ a, CertClockCall s t a j := by
  obtain ⟨pt,descent,ch⟩ := Clock.pushedFrame p call
  have frame : Fr t 0x164 5 [pcAt j] :=
    ⟨pt.mapped,pt.wide,pt.ready,pt.rip,pt.bank.free.fewer (by omega),
      pt.bank.used.1,pt.bank.used.2.1,trivial⟩
  obtain ⟨a,w,q⟩ := ClockCode.toRequest frame
  obtain ⟨x,y,bank⟩ := q.bank
  have high := bank.free.low
  have len := q.size
  have depth : (stackPtr t).toNat + 8 = (stackPtr s).toNat := descent.rsp
  exact ⟨a,⟨call,q,descent.path.join q.path,depth,by omega,ch,
    (ch.expand (by omega) (Nat.le_refl _)).then (q.delta.expand (by omega) (by omega))⟩,.cons cert w⟩

theorem CertClockCall.resume (h : CertClockCall s t a j) (p : Fr s i n vs)
    (edge : env.syscall a b) (r : Clock.Response a b value)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide) :
    ∃ u, CertClockBack env s a b u j n vs value := by
  have q := h.request
  obtain ⟨x,y,pb,ch⟩ := Clock.recover q r
  obtain ⟨c,pc,wc,mc,sc,bp,kc⟩ := ClockCode.fromStub pb
  have ptr : stackPtr c = gpr a 6 := by rw [sc,r.sp,q.buf]
  have val : Clock.Sampled (stackPtr c) c value := by
    have sample := r.sample
    rw [ptr]
    cases value with
    | error => change (gpr c 0).msb = true; rw [kc 0 (by decide)]; exact sample
    | sample sec nsec =>
      rw [Clock.Sampled,kc 0 (by decide),mc]
      exact sample
  have saved : stackPtr c + 8 + 8 + 8 = stackPtr t := by rw [sc,r.sp,q.sp]
  have base : gpr c 5 = stackPtr c + 8 + 8 := by rw [bp,← saved,BitVec.add_sub_cancel]
  obtain ⟨u,wu,ru,ip,su,mu,bu,vu,ku⟩ := ClockCode.toCaller pc rfl
    (Nat.lt_of_lt_of_le target p.wide) safe base val
  have mix : Mixed env a b [.syscall a b] :=
    .syscall q.pos.ip q.pos.ready q.pos.mapped pinned279 edge
  have sp : stackPtr u = stackPtr s := by
    rw [su,saved,h.push.sp,pushAddr,BitVec.sub_add_cancel]
  have depth := h.depth
  have delta : Binary.Change s u ((stackPtr s).toNat-48) (stackPtr s).toNat := by
    exact (h.spill.expand (by omega) (Nat.le_refl _)).then
      ((ch.expand (by omega) (by omega)).then (.still (mu.trans mc)))
  refine ⟨u,⟨⟨p.next delta (Nat.le_trans (by decide) h.room),p.wide,ru,ip,
    p.bank.next sp delta (Nat.le_refl _)⟩,Mixed.prepend h.path (mix.append (wc.join wu).forget),
    (wc.join wu).forget,?_,sp,vu,delta⟩,wc.join wu⟩
  apply thenKept (singleKept h.push.keep)
  intro k hk
  by_cases eq : k = 5
  · subst k; exact bu
  have ok : ∀ k ∈ preserved, k ≠ 5 → k ∉ ([0,4,5] : List Reg) ∧ k ∉ ([4,5] : List Reg) := by decide
  obtain ⟨nu,nc⟩ := ok k hk eq
  rw [ku k nu,kc k nc,r.saved k hk,q.saved k hk eq]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
