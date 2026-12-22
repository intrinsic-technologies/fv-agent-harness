import Harness.Proofs.ServiceSecureStack
import Harness.Proofs.ServiceElfClock

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {env : Environment σ}
    {i j : Nat} {vs : List Word} {ra : Word}

def ClockSource (env : Environment σ) : Prop :=
  ∀ s : X86.State σ, At s 0x279 → gpr s 0 = 32 → gpr s 7 = 1 →
    DataWritable s (gpr s 6) 8 → DataWritable s (gpr s 6 + 8) 8 →
    ∃ t value, env.syscall s t ∧ Clock.Response s t value

theorem ClockSource.fixed (h : ∃ value, Clock.Contract env value) : ClockSource env := by
  obtain ⟨value,clock⟩ := h
  intro s ip number id first second
  obtain ⟨t,edge,resp⟩ := clock s ip number id first second
  exact ⟨t,value,edge,resp⟩

def ClockRule (env : Environment σ) (allow : Clock.Reading → Prop) : Prop :=
  ∀ s : X86.State σ, At s 0x279 → gpr s 0 = 32 → gpr s 7 = 1 →
    DataWritable s (gpr s 6) 8 → DataWritable s (gpr s 6 + 8) 8 →
    ∃ t value, allow value ∧ env.syscall s t ∧ Clock.Response s t value

theorem ClockSource.any (h : ClockSource env) : ClockRule env (fun _ => True) := by
  intro s ip nr id a b
  obtain ⟨t,value,edge,resp⟩ := h s ip nr id a b
  exact ⟨t,value,trivial,edge,resp⟩

variable [StackModel σ] [Separate σ] {allow : Clock.Reading → Prop}

theorem ClockRule.now (source : ClockRule env allow)
    (p : Launch.Machine.Frame s 0x164 5 [ra]) (target : ra.toNat < memoryLimit σ) :
    ∃ value t, allow value ∧ Clock.Result env s t ra value := by
  obtain ⟨a,q⟩ := Clock.ask p
  obtain ⟨b,value,ok,rEdge,r⟩ := source a q.pos q.syscall q.clockId q.slot₁ q.slot₂
  obtain ⟨x,y,pb,ch⟩ := Clock.recover q r
  obtain ⟨c,pc,wc,mc,sc,bp,kc⟩ := Clock.leaveStub pb
  have ptr : stackPtr c = gpr a 6 := by rw [sc,r.sp,q.buf]
  have val : Clock.Sampled (stackPtr c) c value := by
    have sample := r.sample
    rw [ptr]
    cases value with
    | error => change (gpr c 0).msb = true; rw [kc 0 (by decide)]; exact sample
    | sample sec nsec =>
      rw [Clock.Sampled,kc 0 (by decide),mc]
      exact sample
  have saved : stackPtr c + 8 + 8 + 8 = stackPtr s := by rw [sc,r.sp,q.sp]
  have base : gpr c 5 = stackPtr c + 8 + 8 := by rw [bp,← saved,BitVec.add_sub_cancel]
  obtain ⟨t,wt,rt,ip,st,mt,bt,vt,kt⟩ := Clock.leave pc rfl target base val
  have mix : Mixed env a b [.syscall a b] :=
    .syscall q.pos.ip q.pos.ready q.pos.mapped pinned279 rEdge
  refine ⟨value,t,ok,rt,ip,by rw [st,saved],?_,ch.then (.still (mt.trans mc)),vt,
    ⟨a,b,Mixed.prepend q.path (mix.append (wc.join wt)),q,r⟩⟩
  intro j hj
  by_cases eq : j = 5
  · subst j; exact bt
  have ok : ∀ j ∈ preserved, j ≠ 5 → j ∉ ([0,4,5] : List Reg) ∧ j ∉ ([4,5] : List Reg) := by decide
  obtain ⟨nt,nc⟩ := ok j hj eq
  rw [kt j nt,kc j nc,r.saved j hj,q.saved j hj eq]

theorem ClockRule.sampleRequest (source : ClockRule env allow) (p : Point s i 6 vs)
    (call : Pushed s t 0x164 (pcAt j)) (limit : (pcAt j).toNat < 0x100100000) :
    ∃ (value : Clock.Reading) (u : X86.State σ), allow value ∧ Point u j 6 vs ∧ Stable env s u ∧ gpr u 0 = value.ns ∧
      Binary.Change s u ((stackPtr s).toNat-48) (stackPtr s).toNat ∧
      ∃ a b, Mixed env s u [.syscall a b] ∧ Clock.Request t a (pcAt j) ∧ Clock.Response a b value := by
  obtain ⟨q,d,w,dist⟩ := p.push call
  have f : Launch.Machine.Frame t 0x164 5 [pcAt j] :=
    ⟨q.mapped,q.wide,q.ready,q.rip,q.bank.free,q.bank.used.1,q.bank.used.2.1,trivial⟩
  obtain ⟨value,u,ok,r⟩ := source.now f (Nat.lt_of_lt_of_le limit q.wide)
  have enough := q.high
  have low : globalEnd ≤ (stackPtr t).toNat - 40 := by omega
  have delta := d.join (Delta.stack r.delta low (by omega))
  have sp : stackPtr u = stackPtr s := by
    rw [r.rsp,call.sp,pushAddr,BitVec.sub_add_cancel]
  obtain ⟨a,b,path,req,resp⟩ := r.path
  have go := path.prepend (walk_one call.step)
  have m := Binary.store call.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at m
  refine ⟨value,u,ok,p.after delta r.ready r.rip sp,
    ⟨⟨⟨_,go⟩,sp,delta⟩,thenKept (singleKept call.keep) r.saved,w.then (flags_stack r.delta low)⟩,
    r.answer,?_,a,b,go,req,resp⟩
  exact (m.expand (by omega) (by change (stackPtr t).toNat+8 ≤ _; omega)).then
    (r.delta.expand (by omega) (by omega))

theorem ClockRule.sample (source : ClockRule env allow) (p : Point s i 6 vs)
    (call : Pushed s t 0x164 (pcAt j)) (limit : (pcAt j).toNat < 0x100100000) :
    ∃ (value : Clock.Reading) (u : X86.State σ), allow value ∧ Point u j 6 vs ∧ Stable env s u ∧ gpr u 0 = value.ns ∧
      Binary.Change s u ((stackPtr s).toNat-48) (stackPtr s).toNat ∧
      ∃ a b, Mixed env s u [.syscall a b] ∧ Clock.Response a b value := by
  obtain ⟨value,u,ok,q,h,answer,ch,a,b,path,_,resp⟩ := source.sampleRequest p call limit
  exact ⟨value,u,ok,q,h,answer,ch,a,b,path,resp⟩

theorem ClockSource.sample (source : ClockSource env) (p : Point s i 6 vs)
    (call : Pushed s t 0x164 (pcAt j)) (limit : (pcAt j).toNat < 0x100100000) :
    ∃ (value : Clock.Reading) (u : X86.State σ), Point u j 6 vs ∧ Stable env s u ∧ gpr u 0 = value.ns ∧
      ∃ a b, Mixed env s u [.syscall a b] ∧ Clock.Response a b value := by
  obtain ⟨value,u,_,q,h,v,_,path⟩ := source.any.sample p call limit
  exact ⟨value,u,q,h,v,path⟩

end JobChannel.HTTPS.Agent.ServiceElf.Secure
