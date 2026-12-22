import Kernel.Proofs.HighCopySilentHistory
import Kernel.Proofs.HighCopySilentMute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open RunGuardCold MacLog

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem Context.silentHistory {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {rx : Rx} {b x y : PlatformState} {k : Nat}
    (ctx : Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (history : ∀ t, t ≤ k → MacLog.At w e sig b t)
    (normal : Together x y ∨ CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false)
    (noCut : ¬ RunNmi.Cut w e sig b k x)
    (past : MacLog.PreUser (traceWith e sig b) k)
    (done : MacLog.Complete w (MacLog.stores e sig b) (k+1))
    (span : Span e sig (Assembly.Tick w e sig b) 0 b (k+1) (traceWith e sig b (k+1)))
    (quiet : (obsWith e sig b k).uartWrites = []) :
    AtTick w e rx sig b k x y := by
  have _ := normal
  have _ := noCut
  have _ := span
  have _ := quiet
  have hb := ctx.left.initial
  have plan := Mute.Checked.PortCodec.bootResetPC hb sig
  obtain ⟨j,_,_,last,cov,path,ticks⟩ :=
    plan.toPrefix.traceBound (b₀ := b) rfl covered_zero (Nat.zero_le (k+1))
  by_cases lt : k < j
  · exfalso
    have none : ∀ t, t ≤ k+1 → writes (MacLog.stores e sig b) t 0 = [] := by
      intro t
      induction t with
      | zero => intro _; exact writes.zero
      | succ t ih =>
        intro ht
        rw [writes.succ,ih (by omega),List.nil_append]
        exact select.empty.mpr ((ticks t (Nat.zero_le _) (by omega)).2.2 0)
    have seen := done 0
    unfold Seen at seen
    rw [none (k+1) (Nat.le_refl _)] at seen
    simp at seen
  rcases last with eq | post
  · omega
  have reset : ResetAt w e sig b j (traceWith e sig b j) := by
    obtain ⟨_,_,_,_,_,_,_,rst,_⟩ := post.1
    exact ⟨path.map fun _ _ _ _ _ s => s.1,rfl,cov,post,post.mac.1.tables hb,
      (FlowCert.resetCases rst).1⟩
  exact ctx.afterReset pre history past reset (Nat.le_of_not_lt lt)

end Kernel.Proofs.Direct.RunIngress
