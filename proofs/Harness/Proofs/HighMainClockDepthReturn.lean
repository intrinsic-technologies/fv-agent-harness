import Harness.Proofs.HighMainBootProtectReturn
import Harness.Proofs.HighMainClockDepthCall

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
private theorem unchangedDepth (eq : t.external = s.external) : ProtectedWrite s t := by
  refine ⟨?_,LibFoot.GuestStore.still eq⟩
  intro x _
  rw [eq]

omit [Bindings] in
private theorem incrementBound (x : Word) : (x + 8).toNat ≤ x.toNat + 8 := by
  rw [BitVec.toNat_add]
  exact Nat.mod_le _ _

variable [zone : SiteScope]

omit [Separate σ] in
theorem valueOfDepth (h : At s 0x175) (bp : gpr s 5 = stackPtr s + 8 + 8)
    (first : DataReadable s (stackPtr s) 8) (second : DataReadable s (stackPtr s + 8) 8)
    (sample : Clock.Sampled (stackPtr s) s value) :
    ∃ t, StablePath 0 s t 0x18a ∧ DepthWalk (stackPtr s).toNat s t ∧
      gpr t 0 = value.ns ∧ Keep s t [0] := by
  obtain ⟨a,pa,ga,fa,ea⟩ := (StablePath.start (top := 0) h).clockPlain (op := op175 h.wide) 0x178
    (pinned175 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.clockBranch (op := op178 h.wide) 0x188 0x17a 8
    (pinned178 h.wide) pa.ip rfl rfl
  have f : (CoreTransfer.status a).SF = (gpr s 0 &&& gpr s 0).msb :=
    fa.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,f,BitVec.and_self] at pb
  have sa : stackPtr a = stackPtr s := congrFun ga 4
  have sb : stackPtr b = stackPtr s := (congrFun gb 4).trans sa
  have ab : DepthWalk (stackPtr s).toNat s b :=
    .cons ea (Nat.le_refl _) (.one eb (Nat.le_of_eq (congrArg BitVec.toNat sa)))
  have bb := Nat.le_of_eq (congrArg BitVec.toNat sb)
  cases value with
  | error =>
    change (gpr s 0).msb = true at sample
    rw [ite_eq_left sample] at pb
    obtain ⟨t,pt,gt,et⟩ := pb.clockEdit (op := op188 h.wide) 0x18a 0
      ((dword b 0 ^^^ dword b 0).setWidth 64) (pinned188 h.wide) pb.ip rfl rfl
    rw [BitVec.xor_self] at gt
    refine ⟨t,pt,ab.join (.one et bb),by rw [gt]; rfl,?_⟩
    intro j free
    rw [gt,gb,ga,setReg,ite_eq_right (by simpa using free)]
  | sample sec nsec =>
    obtain ⟨ok,x,y⟩ := sample
    rw [ok,ite_eq_right (by decide)] at pb
    have ptr : gpr b 5 + (-16#64) = stackPtr s := by
      rw [gb,ga,bp,BitVec.add_assoc,BitVec.add_assoc,
        show (8 : Word) + (8 + (-16#64)) = 0#64 by decide,BitVec.add_zero]
    obtain ⟨c,pc,gc,ec⟩ := pb.clockEdit (op := op17a h.wide) 0x182 0
      (BitVec.ofInt 64 ((memLoad b.external (gpr b 5 + (-16#64)) 64).toInt * 1000000000))
      (pinned17a h.wide) ⟨pb.ip,by change DataReadable b (gpr b 5 + (-16#64)) 8; rw [ptr]; exact first.of_external_eq pb.mem⟩ rfl rfl
    have later : gpr c 5 + (-8#64) = stackPtr s+8 := by
      rw [gc,gb,ga]
      change gpr s 5 + (-8#64) = _
      rw [bp,BitVec.add_assoc,show (8 : Word) + (-8#64) = 0#64 by decide,BitVec.add_zero]
    obtain ⟨d,pd,gd,ed⟩ := pc.clockEdit (op := op182 h.wide) 0x186 0
      (gpr c 0 + memLoad c.external (gpr c 5 + (-8#64)) 64)
      (pinned182 h.wide) ⟨pc.ip,by change DataReadable c (gpr c 5 + (-8#64)) 8; rw [later]; exact second.of_external_eq pc.mem⟩ rfl rfl
    obtain ⟨t,pt,gt,_,et⟩ := pd.clockPlain (op := op186 h.wide) 0x18a
      (pinned186 h.wide) pd.ip rfl rfl
    have sc : stackPtr c = stackPtr s := by
      change gpr c 4 = gpr s 4
      rw [gc,gb,ga] <;> rfl
    have sd : stackPtr d = stackPtr s := by
      change gpr d 4 = gpr s 4
      rw [gd,gc,gb,ga] <;> rfl
    have depth : DepthWalk (stackPtr s).toNat b t :=
      .cons ec bb (.cons ed (Nat.le_of_eq (congrArg BitVec.toNat sc))
        (.one et (Nat.le_of_eq (congrArg BitVec.toNat sd))))
    rw [pb.mem,ptr,x,BitVec.ofInt_mul,BitVec.ofInt_toInt,
      show BitVec.ofInt 64 1000000000 = 1000000000 from BitVec.ofInt_ofNat 64 1000000000] at gc
    rw [pc.mem,later,y] at gd
    refine ⟨t,pt,ab.join depth,by rw [gt,gd,gc]; simp only [setReg, ite_true]; rfl,?_⟩
    intro j free
    have ne : j ≠ 0 := by simpa using free
    rw [gt,gd,gc,gb,ga]; simp only [setReg,ne,ite_false]

omit [Separate σ] in
theorem fromStubDepth {limit : Nat} (p : Fr s 0x27b 0 (v :: pcAt 0x175 :: vs))
    (room : (stackPtr s).toNat + 16 ≤ limit) :
    ∃ t, Fr t 0x175 0 vs ∧ ProtectedWalk s t ∧ StableWalk 0 s t ∧
      DepthWalk limit s t ∧ t.external = s.external ∧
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
  have below : (stackPtr a).toNat ≤ limit := by
    rw [pop.rsp]
    change (stackPtr s + 8).toNat ≤ limit
    exact Nat.le_trans (incrementBound (stackPtr s)) (by omega)
  refine ⟨t,q.pop last.ready (last.rip.trans q.bank.top) last.mem last.rsp,
    ProtectedWalk.cons e₁ (unchangedDepth pop.mem) (target ip)
      (.one e₂ (unchangedDepth last.mem) (target (last.rip.trans q.bank.top))),
    (StableWalk.still e₁.next pop.mem).join (.still e₂.next last.mem),
    .cons e₁.next (by omega) (.one e₂.next below),last.mem.trans pop.mem,
    by rw [last.rsp,pop.rsp]; rfl,by rw [last.keep 5 (by decide),pop.set,p.bank.top],?_⟩
  intro j hj
  exact (last.keep j (by simp at hj; simp [hj.1])).trans (pop.keep j hj)

omit [Separate σ] in
theorem toCallerDepth {topSP : Nat} (p : Fr s 0x175 0 (v :: ra :: vs)) {bp addr : Word}
    (tail : vs = [bp,addr]) (limit : addr.toNat < memoryLimit σ)
    (safe : SafeReturn addr)
    (ordinary : addr ≠ pcAt 0x49b8 ∧ addr ≠ pcAt 0x1a82 ∧ addr ≠ pcAt 0x18cc)
    (ptr : gpr s 5 = stackPtr s + 8 + 8) (sample : Clock.Sampled (stackPtr s) s value)
    (room : (stackPtr s).toNat + 32 ≤ topSP) :
    ∃ t, ProtectedWalk s t ∧ StableWalk 0 s t ∧ DepthWalk topSP s t ∧
      ReadyToStep t ∧ t.RIP = addr ∧
      stackPtr t = stackPtr s + 8 + 8 + 8 + 8 ∧ t.external = s.external ∧
      gpr t 5 = bp ∧ gpr t 0 = value.ns ∧ Keep s t [0,4,5] := by
  subst vs
  have h : At s 0x175 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,da,va,ka⟩ := valueOfDepth h ptr p.bank.used.1 p.bank.used.2.2.1 sample
  obtain ⟨b,pb,gb,eb⟩ := pa.clockEdit (op := op18a p.wide) 0x18e 4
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
  have sa : stackPtr a = stackPtr s := ka 4 (by decide)
  have ba : (stackPtr a).toNat ≤ topSP := by rw [sa]; omega
  have bb : (stackPtr b).toNat + 16 ≤ topSP := by
    rw [sp]
    have h₁ := incrementBound (stackPtr s)
    have h₂ := incrementBound (stackPtr s + 8)
    omega
  have bc : (stackPtr c).toNat ≤ topSP := by
    rw [pop.rsp]
    change (stackPtr b + 8).toNat ≤ topSP
    exact Nat.le_trans (incrementBound (stackPtr b)) (by omega)
  have depth : DepthWalk topSP s t :=
    (da.mono (larger := topSP) (by omega)).join
      (.cons eb ba (.cons e₁.next (by omega) (.one e₂.next bc)))
  refine ⟨t,pc.safe.join (.one e₂ (unchangedDepth last.mem) miss),
    pc.stable.join (.still e₂.next last.mem),depth,last.ready,last.rip.trans top,
    by rw [last.rsp,pop.rsp,sp]; rfl,last.mem.trans pc.mem,
    (last.keep 5 (by decide)).trans (pop.set.trans upper.2.1),
    by rw [last.keep 0 (by decide),pop.keep 0 (by decide),gb]; exact va,?_⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  rw [last.keep j (by simpa using hj.2.1),pop.keep j (by simpa using hj.2),gb,
    setReg,ite_eq_right hj.2.1,ka j (by simpa using hj.1)]

theorem backStubTypedDepth (h : ClockCall s t a j) (p : Fr s i n vs)
    (edge : env.syscall a b) (r : Clock.Response a b value)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (ordinary : ProtectedOffset j := by decide) :
    TypedBackDepth env s a b j n vs value := by
  have q := h.request
  obtain ⟨x,y,pb,ch⟩ := Clock.recover q r
  have start : (stackPtr b).toNat + 48 = (stackPtr s).toNat := by
    rw [r.sp]
    have len := q.size
    have depth := h.depth
    omega
  obtain ⟨c,pc,wc,stableC,depthC,mc,sc,bp,kc⟩ :=
    fromStubDepth (limit := (stackPtr s).toNat) pb (by omega)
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
  have room : (stackPtr c).toNat + 32 ≤ (stackPtr s).toNat := by
    rw [sc]
    have h₁ := incrementBound (stackPtr b)
    have h₂ := incrementBound (stackPtr b + 8)
    omega
  obtain ⟨u,wu,stableU,depthU,ru,ip,su,mu,bu,vu,ku⟩ :=
    toCallerDepth pc rfl (Nat.lt_of_lt_of_le target p.wide) safe ordinary base val room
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
    (stableC.join stableU).mono (Nat.zero_le _),depthC.join depthU⟩
  apply thenKept (singleKept h.push.keep)
  intro k hk
  by_cases eq : k = 5
  · subst k; exact bu
  have ok : ∀ k ∈ preserved, k ≠ 5 → k ∉ ([0,4,5] : List Reg) ∧ k ∉ ([4,5] : List Reg) := by decide
  obtain ⟨nu,nc⟩ := ok k hk eq
  rw [ku k nu,kc k nc,r.saved k hk,q.saved k hk eq]

theorem backTypedDepth (h : CertClockCall s t a j) (p : Fr s i n vs)
    (edge : env.syscall a b) (r : Clock.Response a b value)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (ordinary : ProtectedOffset j := by decide) :
    TypedBackDepth env s a b j n vs value :=
  backStubTypedDepth (env := env) h.toClockCall p edge r target safe ordinary

end BootTime
end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
