import Harness.Proofs.ServiceElfClock
import Harness.Proofs.Broker.WriteFrame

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

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t a b u : X86.State σ} {i j n : Nat} {vs : List Word}
    {env : Environment σ} {value : Clock.Reading}

structure ClockCall (s t a : X86.State σ) (j : Nat) : Prop where
  push : Pushed s t 0x164 (pcAt j)
  request : Clock.Request t a (pcAt j)
  path : Walk s a
  depth : (stackPtr t).toNat + 8 = (stackPtr s).toNat
  room : floor ≤ (stackPtr s).toNat - 48
  spill : Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat
  delta : Binary.Change s a ((stackPtr s).toNat-48) (stackPtr s).toNat

structure ClockBack (env : Environment σ) (s a b u : X86.State σ)
    (j n : Nat) (vs : List Word) (value : Clock.Reading) : Prop where
  frame : Fr u j n vs
  path : Mixed env s u [.syscall a b]
  after : Walk b u
  saved : Kept s u
  sp : stackPtr u = stackPtr s
  answer : gpr u 0 = value.ns
  delta : Binary.Change s u ((stackPtr s).toNat-48) (stackPtr s).toNat

variable [StackModel σ] [Separate σ]

theorem clockCall (p : Fr s i (n+6) vs) (call : Pushed s t 0x164 (pcAt j)) :
    ∃ a, ClockCall s t a j := by
  obtain ⟨pt,descent,ch⟩ := Clock.pushedFrame p call
  have frame : Fr t 0x164 5 [pcAt j] :=
    ⟨pt.mapped,pt.wide,pt.ready,pt.rip,pt.bank.free.fewer (by omega),
      pt.bank.used.1,pt.bank.used.2.1,trivial⟩
  obtain ⟨a,q⟩ := Clock.ask frame
  obtain ⟨x,y,bank⟩ := q.bank
  have high := bank.free.low
  have len := q.size
  have depth : (stackPtr t).toNat + 8 = (stackPtr s).toNat := descent.rsp
  exact ⟨a,call,q,descent.path.join q.path,depth,by omega,ch,
    (ch.expand (by omega) (Nat.le_refl _)).then (q.delta.expand (by omega) (by omega))⟩

theorem ClockCall.resume (h : ClockCall s t a j) (p : Fr s i n vs)
    (edge : env.syscall a b) (r : Clock.Response a b value)
    (target : (pcAt j).toNat < 0x100100000 := by decide) :
    ∃ u, ClockBack env s a b u j n vs value := by
  have q := h.request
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
  have saved : stackPtr c + 8 + 8 + 8 = stackPtr t := by rw [sc,r.sp,q.sp]
  have base : gpr c 5 = stackPtr c + 8 + 8 := by rw [bp,← saved,BitVec.add_sub_cancel]
  obtain ⟨u,wu,ru,ip,su,mu,bu,vu,ku⟩ := Clock.leave pc rfl
    (Nat.lt_of_lt_of_le target p.wide) base val
  have mix : Mixed env a b [.syscall a b] :=
    .syscall q.pos.ip q.pos.ready q.pos.mapped pinned279 edge
  have sp : stackPtr u = stackPtr s := by
    rw [su,saved,h.push.sp,pushAddr,BitVec.sub_add_cancel]
  have depth := h.depth
  have delta : Binary.Change s u ((stackPtr s).toNat-48) (stackPtr s).toNat := by
    exact (h.spill.expand (by omega) (Nat.le_refl _)).then
      ((ch.expand (by omega) (by omega)).then (.still (mu.trans mc)))
  refine ⟨u,⟨p.next delta (Nat.le_trans (by decide) h.room),p.wide,ru,ip,
    p.bank.next sp delta (Nat.le_refl _)⟩,Mixed.prepend h.path (mix.append (wc.join wu)),
    wc.join wu,?_,sp,vu,delta⟩
  apply thenKept (singleKept h.push.keep)
  intro k hk
  by_cases eq : k = 5
  · subst k; exact bu
  have ok : ∀ k ∈ preserved, k ≠ 5 → k ∉ ([0,4,5] : List Reg) ∧ k ∉ ([4,5] : List Reg) := by decide
  obtain ⟨nu,nc⟩ := ok k hk eq
  rw [ku k nu,kc k nc,r.saved k hk,q.saved k hk eq]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
