import Kernel.Proofs.VisitClockCallEntry
import Kernel.Proofs.FamilyExecValidatorPool

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel
open SlotModel.TrapLanding
open SlotModel.SysTransition (PidStep DispatchStep)
open SlotModel.ProcessRun.ExecPre (pool_stable)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {o r : StepObs} {k t : Nat} {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem poolOutside (hw : valid w) (hp : c6iMetalLayout.ramfsPool.contains p) :
    SlotModel.NanoTime.outside w p := by
  have bound : 0x100000000 ≤ p.toNat ∧ p.toNat < 47 * 2^30 := hp
  refine ⟨pool_stable hw hp,?_⟩
  intro ws
  have := SlotModel.Workspace.bounds ws
  omega

private theorem enterPool {u : Bool} (h : Trap.Pause u w e sig k a b c o r) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external b.cpu.external := by
  intro q hp
  have stay := pool_stable h.before.world hp
  have cpu := RunNmi.enter_frame e (raiseSignal (sig k) a) q stay.1
  rw [(raised_fields (sig k) a).2.2.2.2.1] at cpu
  exact (h.enter.frame q stay.2).trans cpu

theorem debugPool (s : Debug.Physical w e sig k b c o) :
    Frame c6iMetalLayout.ramfsPool.contains b.cpu.external c.cpu.external := by
  rcases s with step | ⟨i,db,h,pre,eq⟩
  · rcases step.step with (irq | ⟨_,ret⟩) | ⟨_,_,back⟩
    · cases irq with
      | enter q => exact enterPool q
      | leave q =>
        intro z hz
        exact (q.trip.restore.frame z (pool_stable q.before.world hz)).trans
          (enterPool q z hz).symm
    · obtain ⟨_,issue,svc⟩ := ret.bus
      have cpu := issue.frame
      rw [(raised_fields (sig k) b).2.2.2.2.1] at cpu
      refine (cpu.mono ?_).trans (svc.frame.mono fun _ hp => (pool_stable ret.before.world hp).2)
      rintro p hp (ws|ist)
      · exact (poolOutside ret.before.world hp).2 ws
      · have bound : 0x100000000 ≤ p.toNat ∧ p.toNat < 47 * 2^30 := hp
        unfold Trap.Ist at ist
        omega
    · rw [← (raised_fields (sig k) b).2.2.2.2.1]
      exact back.svc.frame.mono fun _ hp => (pool_stable back.before.world hp).2
  let x := raiseSignal (sig k) b
  let y := UserFault.debugResult e x
  have hw := h.landing.1.world
  have cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) x.cpu.external y.external.ram := by
    rw [show x.cpu.external = b.cpu.external from (raised_fields (sig k) b).2.2.2.2.1]
    exact h.retirement.writes.nic
  have svc := (Service.precise (e := e) (t := y) hw (pre.raise (sig k)) cpu).1
  have raw : Frame (fun p => ¬ TrapFrameBytes c6iMetalLayout p) x.cpu.external y.external.ram := by
    unfold y UserFault.debugResult
    rw [UserFault.kernel_external]
    exact (UserFault.kernelFrame (input e x)).frame (input e x).external
  rw [show x.cpu.external = b.cpu.external from (raised_fields (sig k) b).2.2.2.2.1] at raw
  rw [← show (complete e x y).1 = c from congrArg Prod.fst eq]
  refine (raw.mono ?_).trans (svc.mono fun _ hp => (pool_stable hw hp).2)
  intro q hp
  have bound : 0x100000000 ≤ q.toNat ∧ q.toNat < 47 * 2^30 := hp
  change ¬ ((0x123ffd0 ≤ q.toNat ∧ q.toNat < 0x1240000) ∨
    (0x121ffd0 ≤ q.toNat ∧ q.toNat < 0x1220000))
  omega

theorem dispatchPool (hw : valid w) (s : DispatchStep w e sig k b c o) :
    Frame c6iMetalLayout.ramfsPool.contains b.cpu.external c.cpu.external :=
  s.elim debugPool fun step =>
    (SlotModel.ClockRow.checkedOutside step).mono fun _ hp => poolOutside hw hp

theorem poolSpan (hw : valid w) (span : Span e sig (PidStep w e sig) k b t c) :
    Frame c6iMetalLayout.ramfsPool.contains b.cpu.external c.cpu.external :=
  span.fold (fun _ y => Frame c6iMetalLayout.ramfsPool.contains b.cpu.external y.cpu.external)
    (.refl _) fun _ _ _ _ prev _ tick => prev.trans (dispatchPool hw tick.dispatch)

end Kernel.Proofs.Direct.ProcessFiles
