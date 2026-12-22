import Kernel.Proofs.NicBarNetVisit
import Kernel.Proofs.AssemblySliceEnd

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open Assembly.Slice (Program ScheduledReturn adminStartup launchOfFirst)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e source : PlatformEnv} {sig : SignalSchedule}
  {b start : PlatformState} {i j k l m d t : Nat} {up : Bool} {ip entry sp : Addr}

theorem peer_bound
    (history : Span e sig (UserRun.UserEdge w e sig b 0) i (traceWith e sig b i)
      (j+1) (traceWith e sig b (j+1))) (cover : CoveredPrefix e sig b i)
    (kernel : ∀ u, j+1 ≤ u → u < l → (traceWith e sig b u).cpu.CPL = 0)
    (low : i < t)
    (ret : Assembly.Slice.Returned w e sig b k 3 ip entry sp d
      (traceWith e sig b d) t (traceWith e sig b t)) : l ≤ t := by
  obtain ⟨_,_,_,_,_,_,_,fresh⟩ := ret.visit
  have user : UserRun.Ready 1 (traceWith e sig b t) := fresh.ready.1
  apply Nat.le_of_not_gt
  intro early
  rcases Nat.lt_or_ge j t with past | before
  · have bad := (kernel t past early).symm.trans user.slot.user.cpl
    contradiction
  · have steps := (history.traced (b₀ := b) rfl cover).2.2
    cases t with
    | zero => omega
    | succ u =>
      have active := (steps u (Nat.le_of_lt_succ low) (by omega)).active
      have bad := Option.some.inj (active.symm.trans user.slot.active)
      exact (by decide : (0 : Fin 16) ≠ 1) bad

theorem Uncharged.beforePeer (h : Uncharged e sig b i (traceWith e sig b i))
    (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i)
    (code : Program (traceWith e sig b i)) (low : i < l)
    (history : Span e sig (UserRun.UserEdge w e sig b 0) i (traceWith e sig b i)
      (j+1) (traceWith e sig b (j+1)))
    (kernel : ∀ u, j+1 ≤ u → u < l → (traceWith e sig b u).cpu.CPL = 0) :
    Uncharged e sig b l (traceWith e sig b l) ∧ Registry.Launch (traceWith e sig b) i ∧
      ∀ t, i ≤ t → t < l → Obligation w e sig b t := by
  have startPlan := (adminStartup hb (RunGuardCold.adminPath hb sig)).toPrefix
  obtain ⟨_,chosen,_,_⟩ := Assembly.Slice.fromStartup hb startPlan first
  obtain ⟨_,_,_,_,_,init⟩ := launchOfFirst chosen.2
  obtain ⟨d,t,_,_,hi,_,_,post,ticks,last⟩ := h.observeUntil (n := l-1)
    hb startPlan first init code (by omega)
  have eq : t = l := by
    rcases last with eq | ⟨k,ik,kd,dt,returned⟩
    · omega
    · have lb := peer_bound history h.before.cover kernel (by omega : i < t) returned
      omega
  subst t
  exact ⟨post,init.out.launch,ticks⟩

end Kernel.Proofs.Direct.NetRun
