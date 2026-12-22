import Kernel.Proofs.ProcessDescriptorsResumeSpec
import Kernel.Proofs.ProcessDescriptorsResumeApplied
import Kernel.Proofs.HighCopyIngressBacking
import Kernel.Proofs.ProcessSwitchFault
import Kernel.Proofs.RunGuardPhysicalReapTables
import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.ProcessFilesPhysical
import Kernel.Proofs.BlockFrameHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open ProcessFiles (physicalApplied unique)
open ResumeCells (Scheduled openCells closeCells)
open SlotModel.ProcessRun (fdBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

def ResumeCells.FirstIndex : Prop :=
  ∀ {w e sig b m x l}, ProcessSwitch.Approach w e sig b m x →
    SlotModel.Schedule.stateWord x.cpu.external 1 = 1 →
    let s := traceWith e sig b
    m ≤ l → CoveredPrefix e sig b l → (s l).cpu.CPL = 3 →
    (∀ t, m ≤ t → t < l → (s t).cpu.CPL ≠ 3) →
    (∀ t, m ≤ t → t ≤ l → Transport.live link (s t) 1) →
    ∀ f, FsRun.number (s l).cpu.external 1 f = FsRun.number x.cpu.external 1 f

omit [Kernel.Proofs.NetworkConfig] in
private theorem firstSince {s : TraceStates} {m l : Nat} (ml : m ≤ l) (user : (s l).cpu.CPL = 3) :
    ∃ d, m ≤ d ∧ d ≤ l ∧ (s d).cpu.CPL = 3 ∧ ∀ t, m ≤ t → t < d → (s t).cpu.CPL ≠ 3 := by
  have seen : ∃ t, t ≤ l-m ∧ (s (m+t)).cpu.CPL = 3 :=
    ⟨l-m,Nat.le_refl _,by rw [Nat.add_sub_of_le ml]; exact user⟩
  obtain ⟨d,lo,first⟩ := RunIngress.firstUserUpTo (fun t => s (m+t)) (l-m) seen
  refine ⟨m+d,by omega,by omega,first.1,?_⟩
  intro t mt td
  have silent : (s (m+(t-m))).cpu.CPL ≠ 3 := first.2 (t-m) (by omega)
  rw [Nat.add_sub_of_le mt] at silent
  exact silent

theorem resumeUser (schedule : ResumeCells.FirstIndex) {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j t l : Nat}
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (call : Call pin (traceWith e sig b) 1 j)
    (num : nr (traceWith e sig b) j ∈ [4,5])
    (app : Files.Applied (traceWith e sig b) j t)
    (next : Next (traceWith e sig b) 1 j l) (lt : t < l) :
    ∃ d, t < d ∧ d ≤ l ∧ (traceWith e sig b d).cpu.CPL = 3 ∧
      ∀ f : Fin 32, ramReadU16 (traceWith e sig b d).cpu.external (Transport.fdAddr link 1 f) =
        ramReadU16 (traceWith e sig b t).cpu.external (Transport.fdAddr link 1 f) := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono next.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt next.order))
  have user := next.stop.1
  rw [sim.state cov] at user
  unfold nr at num
  rw [pre] at num
  simp only [List.mem_cons, List.not_mem_nil, or_false] at num
  have ready : Scheduled w e sig b 1 j l (fdBytes 1) := by
    rcases num with h | h
    · exact openCells ent issued h next.order user
    obtain ⟨a,m,c,r,am,ml,first,fr,p⟩ := closeCells ent issued h next.order user
    exact ⟨a,m,c,r,am,ml,first,fr.mono fun _ hp => .inr (.inl ⟨1,hp⟩),p⟩
  obtain ⟨a,m,c,r,am,ml,first,fr,p⟩ := ready
  have eq := unique (physicalApplied sim (cov.mono (Nat.le_trans (Nat.le_of_lt am) ml)) first) app
  subst a
  have jt := app.order
  obtain ⟨d,md,dl,cpl,silent⟩ := firstSince (s := traceWith e sig b) ml next.stop.1
  have endCells := schedule (ProcessSwitch.approachAnswer p) p.runnable md (cov.mono dl)
    cpl silent (by
      intro z mz zd
      rw [sim.state (cov.mono (Nat.le_trans zd dl))]
      exact ProcessSwitch.nextLive hb cov next z (by omega) (by omega))
  refine ⟨d,by omega,dl,cpl,?_⟩
  intro f
  rw [sim.state (cov.mono (Nat.le_of_lt lt))]
  exact UInt16.toNat_inj.mp ((endCells f).trans (RunGuardCold.ReapTables.number fr f))

theorem descriptorResumeOf (schedule : ResumeCells.FirstIndex) (frame :
    ∀ {w e sig b t j}, Booted pin w e b → CoveredPrefix e sig b t →
      let s := traceWith e sig b
      User s t 1 → j < t → (s j).cpu.CPL = 3 → Away s 1 j t →
      (Call pin s 1 j → nr s j ∉ [4,5,23,27,28,29]) → BlockFrame.Same s 1 j t) :
    DescriptorResume := by
  intro w e sig b j t l hb cov call num app next lt f
  obtain ⟨d,td,dl,cpl,cells⟩ := resumeUser schedule hb cov call num app next lt
  rcases Nat.eq_or_lt_of_le dl with eq | before
  · subst d
    exact cells f
  have jt := app.order
  have same := frame hb cov next.stop before cpl (fun q dq ql => next.away q (by omega) ql)
    (fun c => (next.away d (by omega) before ⟨c.1,c.2.1⟩).elim)
  apply UInt16.toNat_inj.mp
  exact (same.index f).trans (congrArg UInt16.toNat (cells f))

end Kernel.Proofs.Direct.ProcessDescriptors
