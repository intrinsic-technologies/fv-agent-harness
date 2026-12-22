import Kernel.Proofs.BlockedOriginCarry
import Kernel.Proofs.BlockedOriginBound
import Kernel.Proofs.ProcessSwitchAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l : Nat} {u : Option Slot} {v : Slot}

theorem scanRows (hw : valid w) {o : StepObs} (step : ParkScanTick w e sig u k x y o) :
    Frame ProcessRings.RowByte x.cpu.external y.cpu.external := by
  apply (step.frame hw).mono
  intro q hp
  unfold ProcessRings.RowByte at hp
  exact .inr ⟨by omega,by omega⟩

theorem advanceRows (hw : valid w) {o : StepObs} (step : ParkAdvanceTick v w e sig k x y o) :
    Frame ProcessRings.RowByte x.cpu.external y.cpu.external := by
  rcases step with ⟨_,scan⟩ | wake
  · exact scanRows hw scan
  apply wake.outside.mono
  intro q hp
  have := SlotModel.SysTransition.rax_nat v
  have := ProcessRun.field_nat v (off := 688) (by decide)
  have := v.isLt
  unfold ProcessRings.RowByte at hp
  exact ⟨ScanLog.input (.inr ⟨by omega,by omega⟩),
    by unfold Window; omega,by unfold Window; omega⟩

theorem Sleepers.scan (old : Sleepers w e sig b k x) (boot : Booted pin w e b)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (path : Span e sig (ParkScanTick w e sig u) k x l y)
    (fr : Frame ParkOutside x.cpu.external y.cpu.external) : Sleepers w e sig b l y := by
  obtain ⟨covered,_,steps⟩ := path.traced actual cov
  have le : k ≤ l := path.fold (fun t _ => k ≤ t) (Nat.le_refl k)
    fun _ _ _ _ prev _ _ => Nat.le.step prev
  have rows : RowSpan (traceWith e sig b) k l :=
    fun r kr rl => scanRows boot.1 (steps r kr rl)
  apply old.carry
  intro i blocked
  have words := (ParkOutside.peer fr i).held.mono (Q := IssueBytes i) fun _ hp => hp.held
  refine Carried.ofRows boot covered blocked le ?_ words
    ((Frames.scan boot.1 path fr i).reads i) rows
  intro r kr rl hit
  exact absurd ((steps r kr rl).root.1.1.1.priv.1.symm.trans hit.1) (by decide)

theorem Carried.ofPeer {i : Slot} (blocked : BlockedIO y i) (ne : i ≠ v)
    (start : User (traceWith e sig b) k v) (le : k ≤ l)
    (inside : BlockFrame.Interior (traceWith e sig b) k l)
    (words : Frame (IssueBytes i) (traceWith e sig b k).cpu.external y.cpu.external)
    (reads : Frame (UserState.Reads i) (traceWith e sig b k).cpu.external y.cpu.external)
    (own : ∀ {a p wr r ys}, FirstUser (Execution.traceWith e sig b) a →
      k ≤ r → r < l → Commit (Execution.traceWith e sig b) a r p wr ys → owner p wr = v) :
    Carried w e sig b i k (traceWith e sig b k) l y := by
  refine ⟨blocked.prior words,le,?_,words,fun _ => reads,?_⟩
  · intro r kr rl hit
    rcases Nat.eq_or_lt_of_le kr with rfl | lt
    · exact ne (Option.some.inj (hit.2.symm.trans start.2))
    exact inside r lt rl hit.1
  intro j ip old a p wr first issue r kr rl ys event
  exact ne (issue.role.trans (own first kr rl event))

theorem peerCarries : PeerCarries := by
  intro w e sig b i v k l y blocked ne start le inside words reads own
  exact Carried.ofPeer blocked ne start le inside words reads own

theorem scanCarries : ScanCarries := by
  intro w e sig b k l x y u old boot actual cov path fr
  exact old.scan boot actual cov path fr

end Kernel.Proofs.Direct.PipeRetry
