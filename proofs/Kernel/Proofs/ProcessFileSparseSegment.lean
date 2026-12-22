import Kernel.Proofs.FamilyVectorIOFreshWrite
import Kernel.Proofs.VisitReadFreshAccess
import Kernel.Proofs.SysTransitionStrongPark
import Kernel.Proofs.NicAdminMacWriteSteps
import Kernel.Proofs.KeyHandoffFirst
import Kernel.Proofs.ProcessOutWriteSeg
import Kernel.Proofs.ProcessRingsParkStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
open RunGuardCold.Fresh (Tick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {i : Fin 16} {k n l : Nat} {R : Resume.Post}

theorem writeSegmentAt
    (path : Resume.PlanCost e sig
      (ProcessOutside.OutSeg w e sig (i ≠ 0) (SlotModel.HighCopy.PoolLog w)) n k h R)
    (hm : restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (hw : valid w) (atK : traceWith e sig b k = h) (cov : CoveredPrefix e sig b l)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t ≤ l, k+n ≤ t ∧
      Span e sig (ParkPaired w e sig b) k h t (traceWith e sig b t) ∧
      Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
        (SlotModel.HighCopy.PoolLog w) w e sig) k h t (traceWith e sig b t) ∧
      (FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR (traceWith e sig b t).cpu.MXCSR) ∧
      R t (traceWith e sig b t) := by
  have carry := costCarry
    (X := fun j a _ _ => BootPair.ModelReplay w e sig j a ∧ ReadsAt e sig j a)
    (H := fun _ a => restricted w a.cpu.external ∧ a.cpu.CR3 = h.cpu.CR3)
    path.history ⟨hm,rfl⟩ (by
      intro j a c obs _ hit cur
      have secure := (CodeCheck.control hit).1
      refine ⟨⟨secure.modelReplay cur.1,?_⟩,secure.retain cur.1,secure.kept.root.trans cur.2⟩
      by_cases zero : i = 0
      · apply reads_service
        intro slot active
        rw [(SlotModel.Kept.raise a (sig j)).root,cur.2] at active
        exact root zero slot active
      exact (CodeCheck.check hit).2 zero)
  have paired := carry.map (Q := ParkPaired w e sig b) (by
    rintro j a c obs _ ⟨hit,replay,read⟩
    have secure := (CodeCheck.control hit).1
    have kept := NonRow.parkStep (base := b) secure hw (CodeCheck.check hit).1.1
      (CodeCheck.skip hit) (CodeCheck.check hit).1.2
      (fun _ _ hp => PoolLog.not_dma hp) (fun _ _ hp => PoolLog.not_nic hw hp)
    exact ⟨⟨⟨⟨secure.priv.1,(CodeCheck.control hit).2,secure.run,replay,
      .inl secure.live.uart⟩,trap_guard_at secure read⟩,kept⟩,CodeCheck.paired hit⟩)
  obtain ⟨t,c,steps,hi,⟨raw,long,done⟩,_⟩ :=
    KeyHandoff.before_user paired.toPrefix atK (cov.mono le)
      (fun s => s.1.1.1.kernel) le user
  have actual := (steps.traced atK (cov.mono le)).2.1
  subst c
  exact ⟨t,hi,long,steps,
    raw.map (fun _ _ _ _ _ s => (CodeCheck.control s).1),
    RunGuardCold.mxcsrSpan raw (fun s => (CodeCheck.check s).1.2),done⟩

theorem writeSegment
    (path : Resume.PlanCost e sig
      (ProcessOutside.OutSeg w e sig (i ≠ 0) (SlotModel.HighCopy.PoolLog w)) n k h R)
    (hm : restricted w h.cpu.external) (root : h.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (hw : valid w) (atK : traceWith e sig b k = h) (cov : CoveredPrefix e sig b l)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t ≤ l, k+n ≤ t ∧
      Span e sig (Tick w e sig b) k h t (traceWith e sig b t) ∧
      Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
        (SlotModel.HighCopy.PoolLog w) w e sig) k h t (traceWith e sig b t) ∧
      (FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR (traceWith e sig b t).cpu.MXCSR) ∧
      R t (traceWith e sig b t) := by
  have service : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v →
      v = 0 := by
    intro zero slot active
    rw [root,Direct.Schedule.active_slot] at active
    exact (Option.some.inj active).symm.trans zero
  obtain ⟨t,hi,long,steps,secure,mx,done⟩ :=
    writeSegmentAt path hm service hw atK cov le user
  exact ⟨t,hi,long,steps.map (fun _ _ _ _ _ s =>
    .inr (.inr ⟨ParkRich.tick s.1,s.2⟩)),secure,mx,done⟩

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
