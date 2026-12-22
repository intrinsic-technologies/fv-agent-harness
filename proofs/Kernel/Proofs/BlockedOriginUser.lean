import Kernel.Proofs.BlockedOriginCarry
import Kernel.Proofs.AssemblyServiceCut
import Kernel.Proofs.ProcessSwitch

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch
open ProcessRun (field lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {i v : Slot} {k l : Nat}

theorem BlockedIO.two (blocked : BlockedIO x i) : field x i lm.procStateOff = 2 :=
  UInt32.toBitVec_inj.mp ((ProcessRun.field_load x i (off := 688) (by decide)).symm.trans
    blocked.1)

variable [Kernel.Proofs.NetworkConfig]

theorem Sleepers.first (boot : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) :
    Sleepers w e sig b k (traceWith e sig b k) := by
  obtain ⟨⟨_,_,_,install⟩,_⟩ := Assembly.Slice.installedAtFirst boot (adminPath boot sig) first
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,launch,_⟩ := install
  obtain ⟨_,_,_,_,_,scheduled,_,entry⟩ := launch.via
  have roles := scheduled.service.files.roles.frame
    (entry.frame.mono fun _ hp => NetRun.PidRun.launchBytes (.inr hp))
  intro i blocked
  rcases Nat.lt_or_ge i.val 3 with small | big
  · exact absurd ((roles.table.role i small).1.symm.trans blocked.two) (by decide)
  exact absurd ((roles.table.free i big).symm.trans blocked.two) (by decide)

theorem Sleepers.user (old : Sleepers w e sig b k (traceWith e sig b k))
    (boot : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (src : Assembly.User w e sig b k (traceWith e sig b k) v)
    (path : Span e sig (UserRun.UserEdge w e sig b v) k (traceWith e sig b k)
      l (traceWith e sig b l)) : Sleepers w e sig b l (traceWith e sig b l) := by
  obtain ⟨cover,_,steps⟩ := path.traced (b₀ := b) rfl cov
  have le : k ≤ l := path.fold (fun t _ => k ≤ t) (Nat.le_refl k)
    fun _ _ _ _ prev _ _ => Nat.le.step prev
  have log : RowSpan (traceWith e sig b) k l := fun t kt tl =>
    (steps t kt tl).frame.mono fun _ hp => by
      refine FsRun.Records.user_stable ?_ v
      unfold FsRun.Records
      unfold ProcessRings.RowByte at hp
      omega
  have role : Frame ProcessRun.RoleBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b l).cpu.external :=
    path.fold (fun _ z => Frame ProcessRun.RoleBytes (traceWith e sig b k).cpu.external
      z.cpu.external) (.refl _) fun _ _ _ _ prev _ tick =>
        prev.trans (NetRun.DenialVisit.serviceRoleFrame tick)
  have live := (ProcessRun.role_eq role v (off := 688) (by decide) (by decide)).trans src.runnable
  apply old.carry
  intro i blocked
  have ne : i ≠ v := by
    rintro rfl
    exact absurd (live.symm.trans blocked.two) (by decide)
  have words := (Assembly.Slice.PeerFrame.user src path ne).held.mono
    (Q := IssueBytes i) fun _ hp => hp.held
  have reads : Frame (UserState.Reads i) (traceWith e sig b k).cpu.external
      (traceWith e sig b l).cpu.external :=
    path.fold (fun _ z => Frame (UserState.Reads i) (traceWith e sig b k).cpu.external
      z.cpu.external) (.refl _) fun _ _ _ _ prev _ tick => prev.trans (tick.peerReads ne)
  refine Carried.ofRows boot cover blocked le ?_ words reads log
  intro r kr rl user
  apply ne
  rcases Nat.eq_or_lt_of_le kr with rfl | lt
  · exact Option.some.inj (user.2.symm.trans src.cpu.ready.slot.active)
  cases r with
  | zero => omega
  | succ t => exact Option.some.inj (user.2.symm.trans (steps t (by omega) (by omega)).active)

end Kernel.Proofs.Direct.PipeRetry
