import Kernel.Proofs.BlockedOriginHistory
import Kernel.Proofs.ProcessRingsUser
import Kernel.Proofs.FsRunPidInterval

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch ProcessPipeCall
open SlotModel.Schedule (stateWord ParkedBytes)
open SlotModel.SysTransition (procWord SavedFrame savedFrameInside)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i v : Slot} {j k l : Nat} {ip : Addr}

theorem Sleeping.carry (old : Sleeping w e sig b i j ip k x)
    (move : Carried w e sig b i k x l y) : Sleeping w e sig b i j ip l y := by
  refine ⟨Nat.lt_of_lt_of_le old.before move.le,?_,old.saved.frame move.words,?_,?_⟩
  · intro r jr rl
    rcases Nat.lt_or_ge r k with rk | kr
    · exact old.away r jr rk
    exact move.away r kr rl
  · intro ne
    apply (old.reads ne).trans
    apply move.reads
    intro two
    have ax : procWord i x.cpu.external 14 = (traceWith e sig b j).cpu.GPR[0] :=
      old.saved.words.result.read
    apply ne
    unfold nr
    rw [← ax,two]
    rfl
  intro start p wr first issue r jr rl
  rcases Nat.lt_or_ge r k with rk | kr
  · exact old.quiet first issue r jr rk
  exact move.quiet old first issue r kr rl

theorem NewOrCarried.sleepers (step : NewOrCarried w e sig b v j l y)
    (old : Sleepers w e sig b j (traceWith e sig b j)) : Sleepers w e sig b l y := by
  intro i blocked
  rcases step i blocked with ⟨_,ip,created⟩ | move
  · exact ⟨j,ip,created⟩
  obtain ⟨r,ip,pending⟩ := old i move.prior
  exact ⟨r,ip,pending.carry move⟩

theorem Sleepers.carry (old : Sleepers w e sig b k x)
    (step : ∀ i, BlockedIO y i → Carried w e sig b i k x l y) : Sleepers w e sig b l y := by
  intro i blocked
  have move := step i blocked
  obtain ⟨j,ip,pending⟩ := old i move.prior
  exact ⟨j,ip,pending.carry move⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem BlockedIO.prior (blocked : BlockedIO y i)
    (frame : Frame (IssueBytes i) x.cpu.external y.cpu.external) : BlockedIO x i := by
  have words := frame.mono (Q := SavedFrame i) fun _ hp => .inl hp
  have kept := frame.mono (Q := ParkedBytes i) fun _ hp => .inr hp
  have ax : procWord i y.cpu.external 14 = procWord i x.cpu.external 14 :=
    words.load ((savedFrameInside i).sub (8*14) 8 (by decide))
  exact ⟨(kept.load (n := 32) (ParkedBytes.state i)).symm.trans blocked.1,by
    rw [← ax]
    exact blocked.2⟩

def RowSpan (s : TraceStates) (k l : Nat) : Prop :=
  ∀ t, k ≤ t → t < l → Frame ProcessRings.RowByte (s t).cpu.external (s (t+1)).cpu.external

theorem RowSpan.noCommit (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (log : RowSpan (traceWith e sig b) k l) {a r : Nat} (kr : k ≤ r) (rl : r < l)
    {p : Rings.Pipe} {wr : Bool} {ys : List UInt8} :
    ¬ Commit (Execution.traceWith e sig b) a r p wr ys := by
  intro event
  have sim := ProcessBoundary.replay (sig := sig) boot
  have cover := sim.covered.mpr cov
  have differs := (changed event.2).2
  have ar := event.1
  rw [show a + (r-a) = r by omega,show a + (r-a+1) = r+1 by omega] at differs
  apply differs
  unfold Rings.count
  rw [sim.state (cover.mono (Nat.le_of_lt rl)),sim.state (cover.mono rl)]
  exact (ProcessRings.quiet_of_frame (s := traceWith e sig b) (t := r) (p := p)
    (log r kr rl)).cnt.symm

theorem Carried.ofRows (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (blocked : BlockedIO y i) (le : k ≤ l)
    (away : ∀ r, k ≤ r → r < l → ¬ User (traceWith e sig b) r i)
    (words : Frame (IssueBytes i) x.cpu.external y.cpu.external)
    (reads : Frame (UserState.Reads i) x.cpu.external y.cpu.external)
    (log : RowSpan (traceWith e sig b) k l) :
    Carried w e sig b i k x l y := by
  refine ⟨blocked.prior words,le,away,words,fun _ => reads,?_⟩
  intro j ip pending a p wr first issue r kr rl ys
  exact log.noCommit boot cov kr rl

end Kernel.Proofs.Direct.PipeRetry
