import Harness.Spec.Service.Observable
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open JobChannel.HTTPS.Agent
attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {start middle stop next : Nat} {ops tail : List SetupOp}

theorem setupEarlier (h : tlsSetupBefore r stop start ops) (le : middle ≤ start) :
    tlsSetupBefore r stop middle ops := by
  cases ops with
  | nil => trivial
  | cons op ops =>
    obtain ⟨i,j,lo,rest⟩ := h
    exact ⟨i,j,Nat.le_trans le lo,rest⟩

theorem setupExtend (h : tlsSetupBefore r stop start ops) (le : stop ≤ next) :
    tlsSetupBefore r next start ops := by
  induction ops generalizing start with
  | nil => trivial
  | cons op ops ih =>
    obtain ⟨i,j,lo,ij,hi,entry,args,before,after,ip,sp,ok,rest⟩ := h
    exact ⟨i,j,lo,ij,Nat.lt_of_lt_of_le hi le,entry,args,before,after,ip,sp,ok,ih rest⟩

theorem setupAppend (first : tlsSetupBefore r (middle+1) start ops)
    (second : tlsSetupBefore r stop middle tail) (lt : middle < stop) (le : start ≤ middle) :
    tlsSetupBefore r stop start (ops ++ tail) := by
  induction ops generalizing start with
  | nil => exact setupEarlier second le
  | cons op ops ih =>
    obtain ⟨i,j,lo,ij,hi,entry,args,before,after,ip,sp,ok,rest⟩ := first
    rw [List.cons_append]
    exact ⟨i,j,lo,ij,by omega,entry,args,before,after,ip,sp,ok,ih rest (by omega)⟩

theorem setupReady {a b c d : Nat}
    (entry : tlsSetupBefore r (b+1) a
      [.arena,.stream,.config,.roots,.crypto,.defaults,.r1,.r4,.auth,.chain,.rng,
       .protocols,.setup,.hostname,.bio])
    (network : tlsSetupBefore r (c+1) b [.network,.connect])
    (checked : tlsSetupBefore r (d+1) c [.handshake,.verify,.peer,.negotiated])
    (sa : start ≤ a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (ds : d < stop) :
    tlsSetupBefore r stop start (setupOrder ++ confirmation) := by
  have first := setupAppend entry network (Nat.lt_succ_of_le bc) ab
  have all := setupAppend first checked (Nat.lt_succ_of_le cd) (Nat.le_trans ab bc)
  exact setupExtend (setupEarlier all sa) ds

end Harness.Proofs.ServiceObservable
