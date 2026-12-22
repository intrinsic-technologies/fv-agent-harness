import Kernel.Proofs.ProcessSwitchImageVmBoundSpec
import Kernel.Proofs.ProcessSwitchImageVmPlan
import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.ProcessPipeCallAttribution
import Kernel.Proofs.ProcessRingsUser

namespace Kernel.Proofs.Direct.ProcessSwitch.VmImage
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open SlotModel.FsRecovery.Close (UsedAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open PipeRetry (OtherCalls)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {i : Fin 16} {j r k : Nat} {p : Rings.Pipe} {wr : Bool} {xs : List UInt8}

private theorem countSame {m n : Ram} (fr : Frame (BootRow p) m n) :
    ramReadU32 n (Rings.base p + 16) = ramReadU32 m (Rings.base p + 16) := by
  have bp := ProcessRings.base_nat p
  have pv := p.isLt
  have h : (Rings.base p + 16).toNat = (Rings.base p).toNat + 16 :=
    addr_sum (Rings.base p) 16 (by omega)
  have member (i : Nat) (hi : i < 4) : BootRow p (Rings.base p + 16 + BitVec.ofNat 64 i) := by
    unfold BootRow Window
    rw [addr_sum (Rings.base p + 16) i (by omega)]
    omega
  exact ProcessRings.readU32_frame fr (by unfold BootRow Window; omega)
    (member 1 (by decide)) (member 2 (by decide)) (member 3 (by decide))

private theorem noTransfer {s : TraceStates} {o : StepObs} (earlier : k < r)
    (step : Tick r (s r) (s (r+1)) o) (change : Commit s k r p wr xs) : False := by
  have live : Rings.live s k p (r-k) := change.2.1.1
  have used : UsedAt (s r).cpu.external p := by
    have alloc : Rings.allocated s r p = true := by
      let n := r-k-1
      have eq : r-k = n+1 := by dsimp [n]; omega
      rw [eq] at live
      rw [show r = k + (n+1) by omega]
      exact live.2
    have addr : Rings.base p = Transport.pipeAddr link p.val := by
      unfold Rings.base Transport.pipeAddr
      rw [Nat.mul_comm]
    unfold Rings.allocated at alloc
    rw [addr] at alloc
    exact beq_iff_eq.mp alloc
  have dif := (ProcessPipeCall.changed change.2).2
  rw [← Nat.add_assoc,Nat.add_sub_of_le change.1] at dif
  exact dif (congrArg UInt32.toNat (countSame (step.rows p used))).symm

variable [Kernel.Proofs.NetworkConfig]

theorem Tick.noCommit (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (lt : j < r) (step : Tick r (traceWith e sig b r) (traceWith e sig b (r+1)) (obsWith e sig b r))
    (cov : CoveredPrefix e sig b (r+1)) (first : FirstUser (Execution.traceWith e sig b) k)
    (change : Commit (Execution.traceWith e sig b) k r p wr xs) : False := by
  have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
  have cs := sim.covered.mpr cov
  have bound : k ≤ j := Nat.le_of_not_lt fun before =>
    first.2 j before (by
      rw [sim.state (cs.mono (show j ≤ r+1 by omega))]
      exact entry.src.user.cpu.ready.slot.user.cpl)
  refine noTransfer (o := obsWith e sig b r) (by omega) ?_ change
  rw [sim.state cs,sim.state (cs.mono (Nat.le_succ r))]
  exact step

theorem Rows.other {accepts : Nat → Prop} (rows : Rows accepts) : OtherCalls accepts := by
  intro w e sig b j i n ip d entry call nr lt _ bound
  have absent : ¬ Tick d (traceWith e sig b d) (traceWith e sig b (d+1)) (obsWith e sig b d) := by
    intro step
    cases bound with
    | user _ user => exact absurd (step.priv.symm.trans user) (by decide)
    | change first cov event _ =>
      exact step.noCommit entry lt ((ProcessBoundary.replay (sig := sig) entry.here.boot).covered.mp cov) first event
  obtain ⟨l,jl,ld,path,out⟩ := (rows entry call nr).cut call.covered lt absent
  refine ⟨l,_,jl,ld,out.stop,?_,?_⟩
  · intro v blocked
    have ne : v ≠ i := by rintro rfl; exact out.caller blocked.1
    have live := (SlotModel.ProcessRun.Orphan.frame_live
      (c := traceWith e sig b l) (.refl _) v).mpr (.inr blocked.1)
    exact ⟨ne,out.peer v ne live⟩
  intro r jr rl k p wr xs first event
  have hist := path.traced (b₀ := b) rfl call.covered
  exact (hist.2.2 r jr rl).noCommit entry jr (hist.1.mono rl) first event

end Kernel.Proofs.Direct.ProcessSwitch.VmImage
