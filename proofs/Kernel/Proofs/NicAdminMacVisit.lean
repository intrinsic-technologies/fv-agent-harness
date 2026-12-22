import Kernel.Proofs.NicAdminMacDispatch
import Kernel.Proofs.SysTransitionPidFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr}

theorem Continuing.userEdge (pre : Continuing w e sig b k)
    (hw : valid w) (hist : MacLog.At w e sig b k) (step : MacLog.Success e sig b k)
    (edge : UserRun.UserEdge w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    Record w e sig b k ∧ Continuing w e sig b (k+1) := by
  have flags : ∀ u : Fin 4, c6iMetalLayout.kernelCode.contains (MacLog.flagAddr u) := by decide
  have skip := (edge.stores.mac hw).bytes
  have pair := pre.advance step edge.quiet.2.2 (.empty skip)
    (fun off => (MacLog.flag_frame fun j => edge.frame _ (.inl (flags j))).trans off)
  exact ⟨⟨user_protected hw edge.stores,.empty skip,pair.1,
    user_history hist step edge.frame skip pair.1⟩,pair.2⟩

theorem Continuing.userSpan (pre : Continuing w e sig b k)
    (hw : valid w) (hist : MacLog.At w e sig b k)
    (cov : CoveredPrefix e sig b k) (state : traceWith e sig b k = a)
    (path : Span e sig (UserRun.UserEdge w e sig b i) k a l c) :
    Continuing w e sig b l ∧ MacLog.At w e sig b l ∧
      ∀ t, k ≤ t → t < l → Record w e sig b t := by
  refine (path.fold (fun t x => CoveredPrefix e sig b t ∧ traceWith e sig b t = x ∧
    Continuing w e sig b t ∧ MacLog.At w e sig b t ∧ ∀ u, k ≤ u → u < t → Record w e sig b u)
    ⟨cov,state,pre,hist,by intros; omega⟩ ?_).2.2
  rintro t x y o ⟨covered,atT,old,atMac,prior⟩ edge tick
  obtain ⟨after,atY,obs⟩ := edge.actual atT covered
  subst x y o
  obtain ⟨recT,mode⟩ := old.userEdge hw atMac edge tick
  refine ⟨after,rfl,mode,recT.after,?_⟩
  intro u lo hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
  · exact recT
  · exact prior u lo lt

theorem Continuing.issuedGetpid (pre : Continuing w e sig b (j+1))
    (hb : Booted pin w e b) (hist : MacLog.At w e sig b (j+1))
    (issued : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 31) :
    Resume.PrefixPlan e sig (fun t x y o =>
      Assembly.Tick w e sig b t x y o ∧ MacLog.Checks w e sig b t)
      (j+1) (traceWith e sig b (j+1)) (fun l c =>
        PidVisit w e sig b j n i ip l c ∧ Continuing w e sig b l ∧ MacLog.At w e sig b l) := by
  obtain ⟨_,_,plan⟩ := issued.getpidHistory nr
  have path := pre.prefix hb.1 hist issued.covered rfl plan.toPrefix
    (fun h => h.elim (fun s => s.1.1.quiet)
      (fun s => ⟨s.request.beforeStore,s.request.kernel.live.quiet.2.2⟩))
  apply path.map
  rintro _ _ _ _ _ ⟨step | step,log⟩
  · exact ⟨DispatchStep.tick (.inl step.1.1.1) step.2.1,log⟩
  · exact ⟨DispatchStep.tick (.inr step.request.kernel) step.control,log⟩

end Kernel.Proofs.Direct.NicAdmin.Mac
