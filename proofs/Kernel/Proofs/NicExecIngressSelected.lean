import Kernel.Proofs.NicExecIngressLocal
import Kernel.Proofs.IngressRunFirstHorizon

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable Assembly Assembly.Slice
open RunGuardCold (FirstStop adminPath)
open SlotModel.SysTransition (IssuedCall PidVisit PidFresh)
open SlotModel.Schedule (successor)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y z a : PlatformState} {k j l m n : Nat} {i : Fin 16} {entry sp ip : Addr}
  {o r : StepObs} {up : Bool}

theorem Context.fromFirst (ctx : Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) (lo : n ≤ k)
    (pre : PrivateBacked (traceWith e sig b n).cpu.external) :
    AtTick w e rx sig b k x y ∨ Remainder w e sig b k := by
  have hb := ctx.left.initial
  have admin : AdminPath w e sig b := adminPath hb sig
  have start : Assembly.Startup FirstStop w e sig b := (adminStartup hb admin).toPrefix
  by_cases code : Program (traceWith e sig b n)
  · obtain ⟨l,after,bound,stop,ticks⟩ := firstHorizon hb start first code lo
    rcases Nat.eq_or_lt_of_le bound with endAt | earlier
    · subst l
      have back := backingThrough lo pre fun t low high =>
        (ticks t low (Nat.lt_succ_of_lt high)).backed
      have hit := ticks k lo (Nat.lt_succ_self _)
      obtain rfl := ctx.left.actual
      exact .inl (hit.compare ctx back)
    obtain ⟨_,_,_,_,_,_,_,req,out⟩ := stop.resolve_left (Nat.ne_of_lt earlier)
    have done := returnedVisit hb first code req out
    exact ctx.peerCase done (Nat.le_of_lt_succ earlier)
      (backingThrough (Nat.le_of_lt after) pre (fun t low high => (ticks t low high).backed))
  obtain ⟨here,chosen,_,_⟩ := fromStartup hb start first
  exact .inr (.inl ⟨n,lo,first,installedAtFirst hb admin first,here,chosen,chosen.2.registration,code⟩)

end Kernel.Proofs.Direct.RunIngress
