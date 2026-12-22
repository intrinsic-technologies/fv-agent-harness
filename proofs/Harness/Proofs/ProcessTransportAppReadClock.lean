import Harness.Proofs.ProcessTransportAppReadClockSpec
import Harness.Proofs.ProcessAppSendActive

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
local notation "Fr" => Launch.Machine.Frame

variable {r : KernelRun} {k n t i j d : Nat} {s x a b : Slot.CPU}
    {cfg : FilterConfig} {z : Socket} {vs : List CoreTransfer.Word}
    {env : Environment Slot.Mem} {value : Clock.Reading}

theorem ask [zone : SiteScope] (p : Fr s i (d+6) vs) (call : Pushed s x 0x164 (pcAt j)) :
    ∃ a, ClockCall s x a j ∧ CertWalk x a := by
  obtain ⟨pt,descent,ch⟩ := Clock.pushedFrame p call
  have frame : Fr x 0x164 5 [pcAt j] :=
    ⟨pt.mapped,pt.wide,pt.ready,pt.rip,pt.bank.free.fewer (by omega),
      pt.bank.used.1,pt.bank.used.2.1,trivial⟩
  obtain ⟨a,w,q⟩ := ClockCode.toRequest frame
  obtain ⟨_,_,bank⟩ := q.bank
  have high := bank.free.low
  have len := q.size
  have depth : (stackPtr x).toNat + 8 = (stackPtr s).toNat := descent.rsp
  exact ⟨a,⟨call,q,descent.path.join q.path,depth,by omega,ch,
    (ch.expand (by omega) (Nat.le_refl _)).then (q.delta.expand (by omega) (by omega))⟩,w⟩

private theorem span (call : ClockCall s x a j) :
    Window.Span Slot.pages (gpr a 6).toNat 16 := by
  have first : Window.Span Slot.pages (gpr a 6).toNat 8 := call.request.slot₁.safe
  have second : Window.Span Slot.pages (bump (gpr a 6) 8).toNat 8 := call.request.slot₂.safe
  rw [Window.advanced first (Nat.le_refl _)] at second
  intro i lt
  by_cases low : i < 8
  · exact first i low
  have h := second (i-8) (by omega)
  rw [show (gpr a 6).toNat + 8 + (i-8) = (gpr a 6).toNat + i by omega] at h
  exact h

theorem sample (h : Linked r k n t cfg z a) (p : Horizon r k t)
    (view : ViewAt r k t) (dispatch : Dispatches r k t) (call : ClockCall s x a i) :
    WireFromTls r t ∨ ∃ m b value, n < m ∧ Linked r k m t cfg z b ∧
      (physicalEnv r k t).syscall a b ∧ Clock.Response a b value ∧ NoSend r (k+n) (k+m) := by
  have site : CallbackSite a.RIP := by rw [call.request.pos.ip]; decide
  rcases h.issueQuiet p dispatch (codeAt call.request.pos Ops.pinned279) site with done |
    ⟨d,lo,lt,here,entry,prior⟩
  · exact .inl done
  have number := here.toBoundary.number (i := 32) call.request.syscall
  rcases here.nonSend p entry (by rw [number]; decide) with done | ⟨m,ord,hi,ret,cut⟩
  · exact .inl done
  have result := view.clock 0 (k+d) (k+m) (by omega) (by omega) entry.call ret.next number
  have live : BoundaryBacked 0 (r.state (k+m)) :=
    view.backed 0 (k+m) (by omega) (by omega) ret.next.stop
  obtain ⟨b,back⟩ := resumeClock here.agree call.request.pos.ready here.mapped live
    ret.restore call.request.syscall (span call)
  have ip : b.RIP = pcAt 0x27b := by
    rw [back.ip,entry.pc,call.request.pos.ip]
    rfl
  obtain ⟨value,resp⟩ := clockReply (a := a) (b := b) result back.ready ip
    back.sp back.saved back.delta back.result
  have after := ret.boundary view (by omega) hi back
  exact .inr ⟨m,b,value,by omega,⟨after,cut,hi⟩,
    entry.reply here.toBoundary ret hi after,resp,prior.join (.kernel entry.call ret.next (here.agree.regs.rip ▸ site))⟩

theorem resume [zone : SiteScope] (h : ClockCall s x a j) (p : Fr s i d vs)
    (edge : env.syscall a b) (r : Clock.Response a b value)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide) :
    ∃ u, CertClockBack env s a b u j d vs value := by
  have q := h.request
  obtain ⟨slot₁,slot₂,pb,ch⟩ := Clock.recover q r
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
  have saved : stackPtr c + 8 + 8 + 8 = stackPtr x := by rw [sc,r.sp,q.sp]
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

theorem enterTimer (run : AppSend.UnsentWalk) (h : Linked r k n t cfg z s)
    (cut : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (step : ServiceStep s x) (start : s.RIP = pcAt i) (dest : x.RIP = pcAt 0x164) :
    WireFromTls r t ∨ ∃ l, n ≤ l ∧ Linked r k l t cfg z x ∧
      (pcAt i ≠ pcAt 0x1863 → pcAt i ≠ pcAt 0x18cb → QueueProof.Unsent r (k+n) (k+l)) := by
  by_cases early : AppSend.BeforeClose (pcAt i)
  · rcases run h cut view forms (.one step (by rw [dest]; decide)) (by rw [start]; exact early)
      with done | ⟨l,le,link,quiet,_⟩
    · exact .inl done
    exact .inr ⟨l,le,link,fun _ _ => quiet⟩
  rcases h.serviceStep cut view forms step (by rw [dest]; decide) (by rw [dest]; decide)
      with done | ⟨l,lt,link⟩
  · exact .inl done
  exact .inr ⟨l,Nat.le_of_lt lt,link,fun first second => False.elim (early ⟨first,second⟩)⟩

theorem clock (active : AppSend.UnsentWalk) : AppClock := by
  intro r k n t i j d cfg z s x vs h cut view forms p push step target safe
  have run : Simulates r k t := cut.simulates view forms
  rcases enterTimer active h cut view forms step p.rip push.rip with done | ⟨l,lt,entered,opening⟩
  · exact .inl done
  obtain ⟨a,call,walk⟩ := ask p push
  rcases entered.walkQuiet cut run walk with done | ⟨o,le,requested,pre⟩
  · exact .inl done
  rcases sample requested cut view (cut.dispatches view) call with
    done | ⟨q,b,value,later,reply,edge,resp,inside⟩
  · exact .inl done
  obtain ⟨u,back⟩ := resume call p edge resp target safe
  rcases reply.walkQuiet cut run back.cert with done | ⟨m,more,last,post⟩
  · exact .inl done
  exact .inr ⟨m,a,b,u,value,by omega,last,
    fun lo hi => (opening lo hi).join (.ofNoSend ((pre.join inside).join post)),call,edge,resp,back⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
