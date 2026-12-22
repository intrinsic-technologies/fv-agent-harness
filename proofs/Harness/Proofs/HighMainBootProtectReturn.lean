import Harness.Proofs.HighMainBootProtectCall
import Harness.Proofs.HighMainBootStubSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
local notation "Fr" => Launch.Machine.Frame

namespace BootTime
open Clock

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t a b u : X86.State σ} {i j n : Nat} {vs : List Word}
    {env : Environment σ} {value : Clock.Reading}

variable {ra v : Word} [StackModel σ] [Separate σ]

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ] in
private theorem unchanged (eq : t.external = s.external) : ProtectedWrite s t := by
  refine ⟨?_,LibFoot.GuestStore.still eq⟩
  intro x _
  rw [eq]

variable [zone : SiteScope]

omit [Separate σ] in
theorem valueOf (h : At s 0x175) (bp : gpr s 5 = stackPtr s + 8 + 8)
    (first : DataReadable s (stackPtr s) 8) (second : DataReadable s (stackPtr s + 8) 8)
    (sample : Clock.Sampled (stackPtr s) s value) :
    ∃ t, StablePath 0 s t 0x18a ∧ gpr t 0 = value.ns ∧ Keep s t [0] := by
  obtain ⟨a,pa,ga,fa⟩ := (StablePath.start (top := 0) h).plain (op := op175 h.wide) 0x178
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
    ∃ t, Fr t 0x175 0 vs ∧ ProtectedWalk s t ∧ StableWalk 0 s t ∧ t.external = s.external ∧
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
    ProtectedWalk.cons e₁ (unchanged pop.mem) (target ip)
      (.one e₂ (unchanged last.mem) (target (last.rip.trans q.bank.top))),
    (StableWalk.still e₁.next pop.mem).join (.still e₂.next last.mem),last.mem.trans pop.mem,
    by rw [last.rsp,pop.rsp]; rfl,by rw [last.keep 5 (by decide),pop.set,p.bank.top],?_⟩
  intro j hj
  exact (last.keep j (by simp at hj; simp [hj.1])).trans (pop.keep j hj)

omit [Separate σ] in
theorem toCaller (p : Fr s 0x175 0 (v :: ra :: vs)) {bp addr : Word}
    (tail : vs = [bp,addr]) (limit : addr.toNat < memoryLimit σ)
    (safe : SafeReturn addr)
    (ordinary : addr ≠ pcAt 0x49b8 ∧ addr ≠ pcAt 0x1a82 ∧ addr ≠ pcAt 0x18cc)
    (ptr : gpr s 5 = stackPtr s + 8 + 8) (sample : Clock.Sampled (stackPtr s) s value) :
    ∃ t, ProtectedWalk s t ∧ StableWalk 0 s t ∧ ReadyToStep t ∧ t.RIP = addr ∧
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
  have miss : ProtectedTarget t := by
    unfold ProtectedTarget
    rw [last.rip,top]
    exact ⟨ordinary.1,ordinary.2.1,fun eq => (ordinary.2.2 eq).elim⟩
  refine ⟨t,pc.safe.join (.one e₂ (unchanged last.mem) miss),
    pc.stable.join (.still e₂.next last.mem),last.ready,last.rip.trans top,
    by rw [last.rsp,pop.rsp,sp]; rfl,last.mem.trans pc.mem,
    (last.keep 5 (by decide)).trans (pop.set.trans upper.2.1),
    by rw [last.keep 0 (by decide),pop.keep 0 (by decide),gb]; exact va,?_⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  rw [last.keep j (by simpa using hj.2.1),pop.keep j (by simpa using hj.2),gb,
    setReg,ite_eq_right hj.2.1,ka j (by simpa using hj.1)]

theorem backStubTyped (h : ClockCall s t a j) (p : Fr s i n vs)
    (edge : env.syscall a b) (r : Clock.Response a b value)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (ordinary : ProtectedOffset j := by decide) :
    TypedBack env s a b j n vs value := by
  have q := h.request
  obtain ⟨x,y,pb,ch⟩ := Clock.recover q r
  obtain ⟨c,pc,wc,stableC,mc,sc,bp,kc⟩ := fromStub pb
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
  obtain ⟨u,wu,stableU,ru,ip,su,mu,bu,vu,ku⟩ := toCaller pc rfl
    (Nat.lt_of_lt_of_le target p.wide) safe ordinary base val
  have mix : Mixed env a b [.syscall a b] :=
    .syscall q.pos.ip q.pos.ready q.pos.mapped pinned279 edge
  have sp : stackPtr u = stackPtr s := by
    rw [su,saved,h.push.sp,pushAddr,BitVec.sub_add_cancel]
  have depth := h.depth
  have delta : Binary.Change s u ((stackPtr s).toNat-48) (stackPtr s).toNat := by
    exact (h.spill.expand (by omega) (Nat.le_refl _)).then
      ((ch.expand (by omega) (by omega)).then (.still (mu.trans mc)))
  refine ⟨u,⟨⟨⟨p.next delta (Nat.le_trans (by decide) h.room),p.wide,ru,ip,
    p.bank.next sp delta (Nat.le_refl _)⟩,Mixed.prepend h.path (mix.append (wc.join wu).walk.forget),
    (wc.join wu).walk.forget,?_,sp,vu,delta⟩,(wc.join wu).walk⟩,wc.join wu,
    (stableC.join stableU).mono (Nat.zero_le _)⟩
  apply thenKept (singleKept h.push.keep)
  intro k hk
  by_cases eq : k = 5
  · subst k; exact bu
  have ok : ∀ k ∈ preserved, k ≠ 5 → k ∉ ([0,4,5] : List Reg) ∧ k ∉ ([4,5] : List Reg) := by decide
  obtain ⟨nu,nc⟩ := ok k hk eq
  rw [ku k nu,kc k nc,r.saved k hk,q.saved k hk eq]

theorem backStub (h : ClockCall s t a j) (p : Fr s i n vs)
    (edge : env.syscall a b) (r : Clock.Response a b value)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (ordinary : ProtectedOffset j := by decide) :
    ∃ u, CertClockBack env s a b u j n vs value ∧ ProtectedWalk b u := by
  obtain ⟨u,back,walk,_⟩ := backStubTyped (env := env) h p edge r target safe ordinary
  exact ⟨u,back,walk⟩

theorem backTyped (h : CertClockCall s t a j) (p : Fr s i n vs)
    (edge : env.syscall a b) (r : Clock.Response a b value)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (ordinary : ProtectedOffset j := by decide) :
    TypedBack env s a b j n vs value :=
  backStubTyped (env := env) h.toClockCall p edge r target safe ordinary

theorem backProtected (h : CertClockCall s t a j) (p : Fr s i n vs)
    (edge : env.syscall a b) (r : Clock.Response a b value)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (ordinary : ProtectedOffset j := by decide) :
    ∃ u, CertClockBack env s a b u j n vs value ∧ ProtectedWalk b u :=
  backStub (env := env) h.toClockCall p edge r target safe ordinary

end BootTime

open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem protectedStubIn (zone : SiteScope) : ProtectedStubIn zone := by
  intro s t i j n vs p call bound target safe ordinary
  obtain ⟨a,clock,walk⟩ := BootTime.enterStub (zone := zone) p call bound
  refine ⟨a,clock,walk,?_⟩
  intro env b v edge response
  exact BootTime.backStub (zone := zone) (env := env) clock p edge response target safe ordinary

theorem protectedStub : ProtectedStub :=
  protectedStubIn SiteScope.all

theorem protectedClock : ProtectedClock := by
  intro s i j site p high
  have h := savedAt p
  rcases site with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨x,call⟩ := h.call p.bank.room 0x164 0x49c0 0xffffb7a4
      (pinned49bb p.wide) rfl rfl (by decide)
    have edge := CertStep.ofStep h (op49bb p.wide) ⟨h.ip,p.bank.room⟩
      (pinned49bb p.wide) (by decide) (by rw [call.rip]; decide) call.step
    obtain ⟨a,clock,path⟩ := BootTime.callProtected (n := 0) p call edge high
    refine ⟨x,a,clock,path,?_⟩
    intro env b v trap resp
    exact BootTime.backProtected (env := env) clock p trap resp
  · obtain ⟨x,call⟩ := h.call p.bank.room 0x164 0x4a95 0xffffb6cf
      (pinned4a90 p.wide) rfl rfl (by decide)
    have edge := CertStep.ofStep h (op4a90 p.wide) ⟨h.ip,p.bank.room⟩
      (pinned4a90 p.wide) (by decide) (by rw [call.rip]; decide) call.step
    obtain ⟨a,clock,path⟩ := BootTime.callProtected (n := 0) p call edge high
    refine ⟨x,a,clock,path,?_⟩
    intro env b v trap resp
    exact BootTime.backProtected (env := env) clock p trap resp

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
