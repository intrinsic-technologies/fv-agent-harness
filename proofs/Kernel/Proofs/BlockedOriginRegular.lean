import Kernel.Proofs.BlockedOriginRegularSpec
import Kernel.Proofs.BlockedOriginVisit
import Kernel.Proofs.BlockedOriginAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {j k l d t m r first n : Nat} {v : Slot}
  {u : Option Slot} {ret : Addr} {idle flag : Bool}

theorem SleepersG.carry (old : SleepersG w e sig b k x) (le : k ≤ l)
    (inside : ∀ q, k ≤ q → q < l → (traceWith e sig b q).cpu.CPL ≠ 3)
    (frames : FramesG x y) : SleepersG w e sig b l y := by
  simp only [SleepersG]
  intro i blocked
  have keep := frames i blocked
  obtain ⟨j,ip,jk,away,saved,good⟩ := old i (blocked.prior keep)
  refine ⟨j,ip,by omega,?_,saved.frame keep,good⟩
  intro q jq ql hit
  rcases Nat.lt_or_ge q k with before | after
  · exact away q jq before hit
  exact inside q after ql hit.1

theorem FreshG.sleepers (move : FreshG w e sig b v j y)
    (old : SleepersG w e sig b j (traceWith e sig b j))
    (user : User (traceWith e sig b) j v) (jl : j < l)
    (inside : BlockFrame.Interior (traceWith e sig b) j l) :
    SleepersG w e sig b l y := by
  simp only [SleepersG]
  intro i blocked
  rcases move i blocked with ⟨_,ip,saved,good⟩ | ⟨ne,keep⟩
  · exact ⟨j,ip,jl,fun q jq ql hit => inside q jq ql hit.1,saved,good⟩
  obtain ⟨r,ip,rj,away,saved,good⟩ := old i (blocked.prior keep)
  refine ⟨r,ip,by omega,?_,saved.frame keep,good⟩
  intro q rq ql hit
  rcases Nat.lt_trichotomy q j with before | rfl | after
  · exact away q rq before hit
  · exact ne (Option.some.inj (hit.2.symm.trans user.2))
  exact inside q after ql hit.1

theorem SleepersG.user (old : SleepersG w e sig b j (traceWith e sig b j))
    (src : Assembly.User w e sig b j (traceWith e sig b j) v)
    (path : Span e sig (UserRun.UserEdge w e sig b v) j (traceWith e sig b j)
      l (traceWith e sig b l)) (jl : j < l)
    (inside : BlockFrame.Interior (traceWith e sig b) j l) :
    SleepersG w e sig b l (traceWith e sig b l) := by
  have role : Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external
      (traceWith e sig b l).cpu.external :=
    path.fold (fun _ z => Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external
      z.cpu.external) (.refl _) fun _ _ _ _ prev _ tick =>
        prev.trans (NetRun.DenialVisit.serviceRoleFrame tick)
  have live := (ProcessRun.role_eq role v (off := 688) (by decide) (by decide)).trans src.runnable
  refine FreshG.sleepers (v := v) ?_ old ⟨src.cpu.ready.slot.user.cpl,src.cpu.ready.slot.active⟩ jl inside
  simp only [FreshG]
  intro i blocked
  have ne : i ≠ v := by
    rintro rfl
    exact absurd (live.symm.trans blocked.two) (by decide)
  exact .inr ⟨ne,(Assembly.Slice.PeerFrame.user src path ne).held.mono fun _ hp => hp.held⟩

theorem advanceFramesG (h : ParkHandler w e sig b u ret idle first n flag d x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      t a m r y) :
    ParkTraceCosted (roundSlot first n) w e sig (fun l z =>
      ParkFacts w e sig b u ret false l z ∧ ScanPlan w e sig b u ret l z ∧ FramesG x z) r y := by
  refine advanceWith (P := fun _ z => FramesG x z) h prev out ?_
  intro l z _ kept own i blocked
  exact retryWords h out kept (fun b => (own b).2) blocked

end Kernel.Proofs.Direct.PipeRetry
