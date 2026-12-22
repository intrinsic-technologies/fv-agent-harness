import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportConnectTraceOutcome
import Harness.Proofs.ProcessTransportConnectTraceChoices
import Harness.Proofs.ProcessTransportConnectPoll

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local instance] SiteScope.noFill
local notation "Fr" => Launch.Machine.Frame
open Secure

variable {s t u a b : Slot.CPU} {n : Nat} {vs : List Word}
    {cfg : FilterConfig} {sock : Socket}

variable {root : Slot.CPU} {pad : Word} {z z' : Socket}

theorem openingResult
    (call : EnterPoll s t 0x3b1 n (connectSaved root pad vs))
    (f : Fr s 0x3ac (n+36) (connectSaved root pad vs))
    (room : globalEnd + 288 ≤ (stackPtr s).toNat)
    (under : (stackPtr s).toNat ≤ (stackPtr root).toNat)
    (ctx : ConnectContext root s)
    (r : Poll.Opening t u (connectSaved root pad vs) cfg z z') :
    (∃ v, ProtectedWalk u v ∧ ConnectExit root u v ∧
      (gpr v 0 = 0xffffffff ∨ (gpr v 0 = 0 ∧ CloseWait v cfg z' ∧
        memLoad v.external Global.state 32 = 2))) ∨
    (z'.phase = .sentSyn ∧ ∃ v, ProtectedPath u v 0x36c ∧
      Fr v 0x36c (n+36) (connectSaved root pad vs) ∧ ConnectContext root v ∧
      ConnectWait v cfg z' ∧ stackPtr v = stackPtr s ∧
      gpr v 15 = gpr s 15 ∧ gpr v 14 = gpr s 14) := by
  obtain ⟨q,sp,kept,writes⟩ := call.restore f room r.frame r.sp r.saved r.writes
  have h := ctx.callee sp kept writes under
  obtain ⟨a,pa,ga⟩ := protectedConnectPollReturn ⟨q.mapped,q.ready,q.wide,q.rip⟩
  have sa : stackPtr a = stackPtr u := congrFun ga 4
  have ha := h.same pa.mem sa (congrFun ga 12) (congrFun ga 13)
  have qa := q.bank.same sa pa.mem
  cases neg : (dword u 0).msb with
  | true =>
    rw [neg] at pa
    have frame : Fr a 0x3e4 (n+36) (connectSaved root pad vs) :=
      ⟨pa.mapped,q.wide,pa.ready,pa.ip,qa⟩
    obtain ⟨v,path,e,fail,_⟩ := failure ha frame
    exact .inl ⟨v,pa.safe.join path,⟨CertWalk.join (zone := SiteScope.all) (CleanProtectedWalk.forgetWalk pa.walk) e.path,e.ready,e.rip,e.sp,e.saved,e.writes⟩,.inl fail⟩
  | false =>
    rw [neg] at pa
    have frame : Fr a 0x361 (n+36) (connectSaved root pad vs) :=
      ⟨pa.mapped,q.wide,pa.ready,pa.ip,qa⟩
    have data : ConnectionData u cfg z' := ⟨r.access,r.route,r.socket neg,r.reach⟩
    rcases r.phase with sent|online
    · have wait : ConnectWait u cfg z' :=
        ⟨data,r.size neg,.inr sent,fun hz => by rw [sent] at hz; cases hz⟩
      obtain ⟨v,pv,fv,wv,due,retry,sv,kv⟩ := openingCheck (wait.same pa.mem (congrFun ga 14)) frame
      have next := ha.same pv.mem sv (kv 12 (by decide)) (kv 13 (by decide))
      exact .inr ⟨sent,v,pa.join pv,fv,next,wv,sv.trans (sa.trans sp),
        due.trans ((congrFun ga 15).trans (kept 15 (by decide))),
        retry.trans ((congrFun ga 14).trans (kept 14 (by decide)))⟩
    · have active : CloseWait u cfg z' := ⟨data,online,r.peer neg online⟩
      obtain ⟨v,path,e,atV,_,out⟩ := established ha frame (active.same pa.mem)
      refine .inl ⟨v,pa.safe.join path,⟨CertWalk.join (zone := SiteScope.all) (CleanProtectedWalk.forgetWalk pa.walk) e.path,e.ready,e.rip,e.sp,e.saved,e.writes⟩,?_⟩
      by_cases good : memLoad v.external Global.state 32 = 2
      · rw [good] at out
        exact .inr ⟨out,atV,good⟩
      · rw [beq_eq_false_iff_ne.mpr good] at out
        exact .inl out

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
