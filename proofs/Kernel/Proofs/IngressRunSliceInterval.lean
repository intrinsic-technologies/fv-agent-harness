import Kernel.Proofs.IngressRunLocalTick
import Kernel.Proofs.AssemblySliceRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (VisitStep change_to_user)
open RunGuardCold (EnteredCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y : PlatformState} {j k : Nat} {I : Invariant} {ip : Addr}

theorem issuedStep (call : SlotModel.SysTransition.IssuedCall w e sig b j 0 3 ip)
    (nr : regRax (traceWith e sig b j).cpu = 31)
    (slots : RunGuardCold.FirstSlots (traceWith e sig b j))
    (active : ProcessRun.field (traceWith e sig b j) 1 ProcessRun.lm.procStateOff = 1)
    (lo : j < k)
    (priv : ∀ p, j < p → p ≤ k → (traceWith e sig b p).cpu.CPL = 0) :
    let s := traceWith e sig b
    SlotModel.SysTransition.DispatchStep w e sig k (s k) (s (k+1)) (obsWith e sig b k) ∨
      VisitStep w e sig 0 k (s k) (s (k+1)) (obsWith e sig b k) := by
  obtain ⟨_,_,plan⟩ := Copy.getpidPath call nr
  obtain ⟨t,after,le,exit,cov,_,ticks⟩ := plan.toPrefix.traceBound (b₀ := b) rfl
    call.covered (Nat.le_succ_of_le lo)
  rcases Nat.eq_or_lt_of_le le with eq | earlier
  · subst t
    exact .inl (ticks k lo (Nat.lt_succ_self _)).2
  have q := exit.resolve_left (Nat.ne_of_lt earlier)
  obtain ⟨entry,sp,role,low,stack⟩ := slots.peer
  have peer := q.context (by decide : (1 : Fin 16) ≠ 0) role
  have visit := change_to_user (k := t) (sig := sig) (ip := entry) (sp := sp) call.env
    q.selected q.answer.toAtSchedule q.currentWord (q.owner.trans slots.owned)
    (q.runWord active) peer low stack
  obtain ⟨l,fromT,byK,stop,_,_,later⟩ := visit.toPrefix.traceBound (b₀ := b) rfl cov
    (Nat.le_of_lt earlier)
  rcases Nat.eq_or_lt_of_le byK with eq | done
  · subst l
    exact .inr (later k (Nat.le_of_lt_succ earlier) (Nat.lt_succ_self _)).2
  obtain ⟨_,_,_,_,_,_,_,fresh⟩ := stop.resolve_left (Nat.ne_of_lt done)
  have kernel := priv l (Nat.le_trans after fromT) (Nat.le_of_lt_succ done)
  have bad := kernel.symm.trans fresh.ready.1.slot.user.cpl
  contradiction

end Kernel.Proofs.Direct.RunIngress
