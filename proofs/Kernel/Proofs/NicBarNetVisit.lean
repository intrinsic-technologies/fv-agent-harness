import Kernel.Proofs.NicBarNetPlans

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open Assembly.Slice (Launch Program Log callerPC)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {S : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k j n t : Nat} {up : Bool} {ip srcIP srcSP entry sp : Addr}

theorem Uncharged.visitUntil (h : Uncharged e sig b k x) (hb : Booted pin w e b)
    (q : Assembly.Slice.Ready w e sig b j n ip entry sp k x) (le : k ≤ t) :
    let s := traceWith e sig b
    ∃ l, k ≤ l ∧ l ≤ t ∧ Span e sig (Log w e sig) k x l (s l) ∧
      Uncharged e sig b l (s l) ∧
      (∀ u, k ≤ u → u < l → Obligation w e sig b u) ∧
      (l = t ∨ k+240 ≤ l ∧ Assembly.Slice.Returned w e sig b j n ip entry sp k x l (s l)) := by
  have start := q.pid.queued
  have plan := SlotModel.Schedule.switch_visit_audited (sig := sig) (k := k) (i := 0) hb.2.1
    start.selected start.answer.toAtSchedule q.current q.peer.owned q.runnable q.peer.context
    q.peer.ipLow q.peer.spLow
  rcases plan.until le with ⟨l,c,path,lo,hi,visit⟩ | ⟨c,path⟩
  · have actual := (path.traced h.before.state h.before.cover).2.1
    subst c
    obtain ⟨post,ticks⟩ := h.audited hb path
    exact ⟨l,by omega,hi,Audit.log path,post,ticks,.inr ⟨lo,q.finish visit.visit⟩⟩
  · have actual := (path.traced h.before.state h.before.cover).2.1
    subst c
    obtain ⟨post,ticks⟩ := h.audited hb path
    exact ⟨t,le,Nat.le_refl _,Audit.log path,post,ticks,.inl rfl⟩

theorem Uncharged.observeUntil (h : Uncharged e sig b k (traceWith e sig b k))
    (hb : Booted pin w e b) (start : Assembly.Startup S w e sig b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k)
    (init : Launch w e sig b k (traceWith e sig b k) up srcIP srcSP entry sp)
    (code : Program (traceWith e sig b k)) (lo : k ≤ n) :
    let s := traceWith e sig b
    ∃ d l, k ≤ d ∧ d ≤ l ∧ l ≤ n+1 ∧ Uncharged e sig b d (s d) ∧
      Span e sig (Log w e sig) d (s d) l (s l) ∧ Uncharged e sig b l (s l) ∧
      (∀ u, k ≤ u → u < l → Obligation w e sig b u) ∧
      (l = n+1 ∨ ∃ j, k ≤ j ∧ j+203 ≤ d ∧ d+240 ≤ l ∧
        Assembly.Slice.Returned w e sig b j 3 (callerPC (s k)) entry sp d (s d) l (s l)) := by
  obtain ⟨cur,chosen,_,_⟩ := Assembly.Slice.fromStartup hb start first
  obtain ⟨d,kd,dn,pre,early,stop⟩ := h.readyUntil chosen.1 cur init.first init.out
    init.device init.peer lo code.b0 code.b1 code.b2 code.b3 code.b4 code.b5 code.b6
  rcases stop with eq | ⟨j,kj,jd,q⟩
  · exact ⟨d,d,kd,Nat.le_refl _,dn,pre,.zero _ _,pre,early,.inl eq⟩
  obtain ⟨l,dl,ln,path,post,late,last⟩ := pre.visitUntil hb q dn
  refine ⟨d,l,kd,dl,ln,pre,path,post,?_,last.imp_right (fun ret => ⟨j,kj,jd,ret⟩)⟩
  intro u low high
  rcases Nat.lt_or_ge u d with before | after
  · exact early u low before
  · exact late u after high

end Kernel.Proofs.Direct.NetRun
