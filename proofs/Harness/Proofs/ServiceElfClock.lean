import Harness.Proofs.ServiceElfClockAsk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Clock
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open Launch.Machine (pushFrameStep textEnd)
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] [Separate σ]
    {s t u root : X86.State σ} {i j n : Nat} {ra v : Word} {vs : List Word}

inductive Reading where
  | error
  | sample (sec nsec : Word)

def Reading.ns : Reading → Word
  | .error => 0
  | .sample sec nsec => sec * 1000000000 + nsec

def Sampled (x : Word) (s : X86.State σ) : Reading → Prop
  | .error => (gpr s 0).msb = true
  | .sample sec nsec => gpr s 0 = 0 ∧ memLoad s.external x 64 = sec ∧
      memLoad s.external (x+8) 64 = nsec

variable {env : Environment σ} {value : Reading}

structure Response (s t : X86.State σ) (value : Reading) : Prop where
  ready : ReadyToStep t
  ip : t.RIP = pcAt 0x27b
  sp : stackPtr t = stackPtr s
  saved : Kept s t
  changed : Binary.Change s t (gpr s 6).toNat ((gpr s 6).toNat+16)
  sample : Sampled (gpr s 6) t value

def Contract (env : Environment σ) (value : Reading) : Prop :=
  ∀ s : X86.State σ, At s 0x279 → gpr s 0 = 32 → gpr s 7 = 1 →
    DataWritable s (gpr s 6) 8 → DataWritable s (gpr s 6 + 8) 8 →
    ∃ t, env.syscall s t ∧ Response s t value

structure Result (env : Environment σ) (s t : X86.State σ) (ra : Word)
    (value : Reading) : Prop where
  ready : ReadyToStep t
  rip : t.RIP = ra
  rsp : stackPtr t = stackPtr s + 8
  saved : Kept s t
  delta : Binary.Change s t ((stackPtr s).toNat-40) (stackPtr s).toNat
  answer : gpr t 0 = value.ns
  path : ∃ a b, Mixed env s t [.syscall a b] ∧ Request s a ra ∧ Response a b value

omit [Separate σ] in
theorem compute (h : At s 0x175) (bp : gpr s 5 = stackPtr s + 8 + 8)
    (first : DataReadable s (stackPtr s) 8) (second : DataReadable s (stackPtr s + 8) 8)
    (sample : Sampled (stackPtr s) s value) :
    ∃ t, Http.Cpu.Path s t 0x18a ∧ gpr t 0 = value.ns ∧ Keep s t [0] := by
  obtain ⟨a,pa,ga,fa⟩ := h.start.plain (op := op175 h.wide) 0x178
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

omit [StackModel σ] in
theorem recover (q : Request root s ra) (r : Response s t value) :
    ∃ x y, Fr t 0x27b 0 [stackPtr root-8,pcAt 0x175,x,y,gpr root 5,ra] ∧
      Binary.Change root t ((stackPtr root).toNat-40) (stackPtr root).toNat := by
  obtain ⟨x,y,b⟩ := q.bank
  have h := q.size
  have lim := (stackPtr root).isLt
  have off : (gpr s 6).toNat = (stackPtr s).toNat + 16 := by
    rw [q.buf,BitVec.add_assoc,BitVec.toNat_add_of_lt] <;>
      simp only [show (8 : Word) + 8 = 16 by decide,show (16 : Word).toNat = 16 by rfl] <;> omega
  have ch := r.changed
  have lo : textEnd ≤ (gpr s 6).toNat := by
    have lt : 0x100300000 ≤ (stackPtr s).toNat := b.free.low
    change 0x100026d6b ≤ _
    omega
  have p : Fr s 0x279 0 [stackPtr root-8,pcAt 0x175,x,y,gpr root 5,ra] :=
    ⟨q.pos.mapped,q.pos.wide,q.pos.ready,q.pos.ip,b⟩
  have old : Upper s (stackPtr s) [stackPtr root-8,pcAt 0x175] :=
    ⟨b.used.1,b.used.2.1,b.used.2.2.1,b.used.2.2.2.1,True.intro⟩
  have kept := Mover.upperBelow ch old
    (by change (stackPtr s).toNat + 16 ≤ _; omega)
  have tail : Upper s (stackPtr s + 8 + 8 + 8 + 8) [gpr root 5,ra] :=
    b.used.2.2.2.2.2.2.2.2
  have tail' := tail.move ch (by
    rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc,
      show (8 : Word)+(8+(8+8)) = 32 by decide,BitVec.toNat_add_of_lt] <;>
      simp only [show (32 : Word).toNat = 32 by rfl] <;> omega)
  refine ⟨memLoad t.external (stackPtr s+8+8) 64,memLoad t.external (stackPtr s+8+8+8) 64,
    ⟨p.next ch lo,p.wide,r.ready,r.ip,?_,?_⟩,q.delta.then (ch.expand (by omega) (by omega))⟩
  · rw [r.sp]; exact b.free.move ch
  · rw [r.sp]
    exact ⟨kept.1,kept.2.1,kept.2.2.1,kept.2.2.2.1,ch.read b.used.2.2.2.2.1,rfl,
      ch.read b.used.2.2.2.2.2.2.1,rfl,tail'⟩

omit [Separate σ] in
theorem leaveStub (p : Fr s 0x27b 0 (v :: pcAt 0x175 :: vs)) :
    ∃ t, Fr t 0x175 0 vs ∧ Walk s t ∧ t.external = s.external ∧
      stackPtr t = stackPtr s + 8 + 8 ∧ gpr t 5 = v ∧ Keep s t [4,5] := by
  have h : At s 0x27b := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,r,ip,pop⟩ := (h.site (pinned27b p.wide)).popReg p.bank.used.1
    0x27c 5 1 (op27b p.wide).step (op27b p.wide).writes rfl rfl rfl
  have q := p.pop r ip pop.mem pop.rsp
  have ha : At a 0x27c := ⟨q.mapped,r,q.wide,ip⟩
  obtain ⟨t,last⟩ := ret (ha.site (pinned27c p.wide)) q.bank.used.1
    (by rw [q.bank.top]; exact Nat.lt_of_lt_of_le (by decide) p.wide) rfl rfl
  refine ⟨t,q.pop last.ready (last.rip.trans q.bank.top) last.mem last.rsp,
    pop.path.join (walk_one last.step),last.mem.trans pop.mem,
    by rw [last.rsp,pop.rsp]; rfl,by rw [last.keep 5 (by decide),pop.set,p.bank.top],?_⟩
  intro j hj
  exact (last.keep j (by simp at hj; simp [hj.1])).trans (pop.keep j hj)

omit [Separate σ] in
theorem leave (p : Fr s 0x175 0 (v :: ra :: vs)) {bp addr : Word}
    (tail : vs = [bp,addr]) (limit : addr.toNat < memoryLimit σ)
    (ptr : gpr s 5 = stackPtr s + 8 + 8) (sample : Sampled (stackPtr s) s value) :
    ∃ t, Walk s t ∧ ReadyToStep t ∧ t.RIP = addr ∧
      stackPtr t = stackPtr s + 8 + 8 + 8 + 8 ∧ t.external = s.external ∧
      gpr t 5 = bp ∧ gpr t 0 = value.ns ∧ Keep s t [0,4,5] := by
  subst vs
  have h : At s 0x175 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,va,ka⟩ := compute h ptr p.bank.used.1 p.bank.used.2.2.1 sample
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
  have pc := pb.next pop.step r ip pop.mem
  have up : Upper c (stackPtr c) [addr] := by
    rw [pop.rsp]
    exact Upper.move upper.2.2 (.still (lo := 0) pop.mem) (Nat.zero_le _)
  have top : stackTop c = addr := up.2.1
  obtain ⟨t,last⟩ := ret (pc.toAt.site (pinned18f p.wide)) up.1
    (by rw [top]; exact limit) rfl rfl
  refine ⟨t,pc.walk.join (walk_one last.step),last.ready,last.rip.trans top,
    by rw [last.rsp,pop.rsp,sp]; rfl,last.mem.trans pc.mem,
    (last.keep 5 (by decide)).trans (pop.set.trans upper.2.1),
    by rw [last.keep 0 (by decide),pop.keep 0 (by decide),gb]; exact va,?_⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  rw [last.keep j (by simpa using hj.2.1),pop.keep j (by simpa using hj.2),gb,
    setReg,ite_eq_right hj.2.1,ka j (by simpa using hj.1)]

theorem now_ns (p : Fr s 0x164 5 [ra]) (target : ra.toNat < memoryLimit σ)
    (clock : Contract env value) : ∃ t, Result env s t ra value := by
  obtain ⟨a,q⟩ := ask p
  obtain ⟨b,edge,r⟩ := clock a q.pos q.syscall q.clockId q.slot₁ q.slot₂
  obtain ⟨x,y,pb,ch⟩ := recover q r
  obtain ⟨c,pc,wc,mc,sc,bp,kc⟩ := leaveStub pb
  have ptr : stackPtr c = gpr a 6 := by rw [sc,r.sp,q.buf]
  have val : Sampled (stackPtr c) c value := by
    have sample := r.sample
    rw [ptr]
    cases value with
    | error => change (gpr c 0).msb = true; rw [kc 0 (by decide)]; exact sample
    | sample sec nsec =>
      rw [Sampled,kc 0 (by decide),mc]
      exact sample
  have saved : stackPtr c + 8 + 8 + 8 = stackPtr s := by rw [sc,r.sp,q.sp]
  have base : gpr c 5 = stackPtr c + 8 + 8 := by rw [bp,← saved,BitVec.add_sub_cancel]
  obtain ⟨t,wt,rt,ip,st,mt,bt,vt,kt⟩ := leave pc rfl target base val
  have mix : Mixed env a b [.syscall a b] :=
    .syscall q.pos.ip q.pos.ready q.pos.mapped pinned279 edge
  refine ⟨t,rt,ip,by rw [st,saved],?_,ch.then (.still (mt.trans mc)),vt,
    ⟨a,b,Mixed.prepend q.path (mix.append (wc.join wt)),q,r⟩⟩
  intro j hj
  by_cases eq : j = 5
  · subst j; exact bt
  have ok : ∀ j ∈ preserved, j ≠ 5 → j ∉ ([0,4,5] : List Reg) ∧ j ∉ ([4,5] : List Reg) := by decide
  obtain ⟨nt,nc⟩ := ok j hj eq
  rw [kt j nt,kc j nc,r.saved j hj,q.saved j hj eq]

end JobChannel.HTTPS.Agent.ServiceElf.Clock
