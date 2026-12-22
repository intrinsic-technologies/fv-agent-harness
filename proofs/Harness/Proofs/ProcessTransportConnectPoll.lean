import Harness.Proofs.ProcessTransportConnectOutcome
import Harness.Proofs.ProcessTransportConnectClosing
import Harness.Proofs.ProcessTransportPollResult
import Harness.Proofs.Broker.WriteFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {root s t u : X86.State σ} {i j n : Nat} {vs : List Word} {pad : Word}
    {cfg : FilterConfig} {z z' : Socket}

theorem EnterPoll.restore (call : EnterPoll s t j n vs)
    (f : Fr s i (n+36) vs) (room : globalEnd + 288 ≤ (stackPtr s).toNat)
    (frame : Fr u j 0 vs) (sp : stackPtr u = stackPtr t + 8)
    (saved : Kept t u) (d : Poll.Writes t u (stackPtr t).toNat 280) :
    Fr u j (n+36) vs ∧ stackPtr u = stackPtr s ∧ Kept s u ∧
      ConnectWrites s u (stackPtr s).toNat := by
  have dist : (stackPtr t).toNat + 8 = (stackPtr s).toNat := call.push.rsp
  have ret : stackPtr u = stackPtr s := by
    rw [sp,call.call.sp,pushAddr,BitVec.sub_add_cancel]
  have push := ConnectWrites.stack call.spill (by omega) (Nat.le_refl _)
  have writes := ConnectWrites.callee (depth := 280) d.change (by omega) d.gap d.guard
  have all := push.join (writes.widen (by omega))
  exact ⟨⟨frame.mapped,f.wide,frame.ready,frame.rip,f.bank.next ret all.change (Nat.le_refl _)⟩,
    ret,thenKept (singleKept call.call.keep) saved,all⟩

theorem EnterPoll.online (call : EnterPoll s t 0xbe6 n vs)
    (f : Fr s 0xbe1 (n+36) vs) (room : globalEnd + 288 ≤ (stackPtr s).toNat)
    (r : Poll.Online t u 0xbe6 vs cfg z z') :
    Fr u 0xbe6 (n+36) vs ∧ stackPtr u = stackPtr s ∧ Kept s u ∧
      ConnectWrites s u (stackPtr s).toNat ∧ CloseWait u cfg z' := by
  obtain ⟨q,sp,k,d⟩ := call.restore f room r.frame r.sp r.saved r.writes
  exact ⟨q,sp,k,d,⟨⟨r.access,r.route,r.socket,r.reach⟩,r.online,r.peer⟩⟩

theorem ConnectContext.callee (h : ConnectContext root s) (sp : stackPtr u = stackPtr s)
    (saved : Kept s u) (writes : ConnectWrites s u (stackPtr s).toNat)
    (under : (stackPtr s).toNat ≤ (stackPtr root).toNat) :
    ConnectContext root u :=
  ⟨by rw [sp,h.sp],(saved 12 (by decide)).trans h.r12,(saved 13 (by decide)).trans h.r13,
    h.writes.join (writes.widen under)⟩

theorem EnterPoll.opening [StackModel σ]
    (call : EnterPoll s t 0x3b1 n (connectSaved root pad vs))
    (f : Fr s 0x3ac (n+36) (connectSaved root pad vs))
    (room : globalEnd + 288 ≤ (stackPtr s).toNat)
    (under : (stackPtr s).toNat ≤ (stackPtr root).toNat)
    (ctx : ConnectContext root s)
    (r : Poll.Opening t u (connectSaved root pad vs) cfg z z') :
    (∃ v, ConnectExit root u v ∧
      (gpr v 0 = 0xffffffff ∨ (gpr v 0 = 0 ∧ CloseWait v cfg z' ∧
        memLoad v.external Global.state 32 = 2))) ∨
    (z'.phase = .sentSyn ∧ ∃ v, CertPath u v 0x36c ∧
      Fr v 0x36c (n+36) (connectSaved root pad vs) ∧ ConnectContext root v ∧
      ConnectWait v cfg z' ∧ stackPtr v = stackPtr s ∧
      gpr v 15 = gpr s 15 ∧ gpr v 14 = gpr s 14) := by
  obtain ⟨q,sp,kept,writes⟩ := call.restore f room r.frame r.sp r.saved r.writes
  have h := ctx.callee sp kept writes under
  obtain ⟨a,pa,ga⟩ := connectPollReturn ⟨q.mapped,q.ready,q.wide,q.rip⟩
  have sa : stackPtr a = stackPtr u := congrFun ga 4
  have ha := h.same pa.mem sa (congrFun ga 12) (congrFun ga 13)
  have qa := q.bank.same sa pa.mem
  cases neg : (dword u 0).msb with
  | true =>
    rw [neg] at pa
    have frame : Fr a 0x3e4 (n+36) (connectSaved root pad vs) :=
      ⟨pa.mapped,q.wide,pa.ready,pa.ip,qa⟩
    obtain ⟨v,e,fail,_⟩ := ha.fail frame
    exact .inl ⟨v,⟨pa.walk.join e.path,e.ready,e.rip,e.sp,e.saved,e.writes⟩,.inl fail⟩
  | false =>
    rw [neg] at pa
    have frame : Fr a 0x361 (n+36) (connectSaved root pad vs) :=
      ⟨pa.mapped,q.wide,pa.ready,pa.ip,qa⟩
    have data : ConnectionData u cfg z' := ⟨r.access,r.route,r.socket neg,r.reach⟩
    rcases r.phase with sent|online
    · have wait : ConnectWait u cfg z' :=
        ⟨data,r.size neg,.inr sent,fun hz => by rw [sent] at hz; cases hz⟩
      obtain ⟨v,pv,fv,wv,due,retry,sv,kv⟩ := (wait.same pa.mem (congrFun ga 14)).check frame
      have next := ha.same pv.mem sv (kv 12 (by decide)) (kv 13 (by decide))
      exact .inr ⟨sent,v,pa.join pv,fv,next,wv,sv.trans (sa.trans sp),
        due.trans ((congrFun ga 15).trans (kept 15 (by decide))),
        retry.trans ((congrFun ga 14).trans (kept 14 (by decide)))⟩
    · have active : CloseWait u cfg z' := ⟨data,online,r.peer neg online⟩
      obtain ⟨v,e,atV,_,out⟩ := ha.established frame (active.same pa.mem)
      refine .inl ⟨v,⟨pa.walk.join e.path,e.ready,e.rip,e.sp,e.saved,e.writes⟩,?_⟩
      by_cases good : memLoad v.external Global.state 32 = 2
      · rw [good] at out
        exact .inr ⟨out,atV,good⟩
      · rw [beq_eq_false_iff_ne.mpr good] at out
        exact .inl out

end JobChannel.HTTPS.Agent.ServiceElf.Transport
