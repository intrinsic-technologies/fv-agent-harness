import Harness.Proofs.ProcessWorkOpen
import Harness.Proofs.ProcessWorkOpenInduction
import Kernel.Proofs.BlockFrameHistory
import Kernel.Proofs.ProcessDescriptorsCloseSpec
import Kernel.Proofs.ProcessFilesClose
import Kernel.Proofs.ProcessLaunch

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct

namespace OpenSupport
open Kernel.Spec.Execution Kernel.Spec.Platform

abbrev ToolsFrame : Prop :=
  ∀ {w e sig b t j}, Booted pin w e b → CoveredPrefix e sig b t →
    let s := traceWith e sig b
    User s t 1 → j < t → (s j).cpu.CPL = 3 → Away s 1 j t →
    (Call pin s 1 j → nr s j ∉ [4,5,23,27,28,29]) → BlockFrame.Same s 1 j t

abbrev CloseApplied := ProcessDescriptors.CloseApplied

private abbrev available (m : X86.Machine.Ram) : Prop :=
  let fd := fun (f : Fin 32) => ramReadU16 m (Transport.fdAddr link 1 f)
  fd 0 ≠ 0 ∧ fd 1 ≠ 0 ∧ fd 2 = 0 ∧ fd 3 = 0

abbrev FailedPipe : Prop :=
  ∀ {w e sig b j l}, Booted pin w e b → Kernel.Proofs.Checked.Execution.CoveredPrefix e sig b l →
    let s := traceWith e sig b
    Call pin s 1 j → Next s 1 j l →
    (s j).cpu.GPR[0].toNat = 27 → (s j).cpu.GPR[6].toNat = 0 →
    available (s j).cpu.external → (s l).cpu.GPR[0].toInt < 0 →
    available (s l).cpu.external
end OpenSupport

variable {r : KernelRun} {h l k n : Nat}

private theorem closePublished (boot : Booted pin r.world r.env r.initial)
    (cov : r.Covered l) (step : Next r.state 1 h l)
    (call : Call pin r.state 1 h) (code : nr r.state h = 5) :
    ∃ t < l, Files.Applied r.state h t := by
  have sim := ProcessBoundary.replay (sig := r.signals) boot
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued boot (cov.mono step.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt step.order))
  have user := step.stop.1
  unfold nr Harness.Spec.Runtime.Run.state at code
  unfold Harness.Spec.Runtime.Run.state at user
  rw [pre] at code
  rw [sim.state cov] at user
  obtain ⟨t,le,applied,_⟩ := ProcessFiles.closeResult ent issued code step.order (.inl user)
  refine ⟨t,Nat.lt_of_le_of_ne le ?_,ProcessFiles.physicalApplied sim (cov.mono le) applied⟩
  intro eq
  subst t
  exact absurd ((applied.kernel l step.order le).symm.trans user) (by decide)

private theorem openStep (boot : Booted pin r.world r.env r.initial)
    (cov : r.Covered (k+n)) (history : Files.History large r.state k (k+n))
    (resume : DescriptorResume r k n) (low : k ≤ h) (high : l ≤ k+n)
    (step : Next r.state 1 h l) (call : Call large r.state 1 h)
    (code : nr r.state h = 4) (pair : ScratchPair r h)
    (d : Fin 32) (which : d.val ∈ [2,3])
    (unused : 0 ≤ (r.state l).cpu.GPR[0].toInt → d.val ≠ 2) : fdCell r l d = 0 := by
  have raw : (r.state h).cpu.GPR[0] = 4 := BitVec.eq_of_toNat_eq code
  have number : Files.Number (r.state h) 1 := by
    left
    rw [raw]
    decide
  obtain ⟨t,lt,applied,ret,_⟩ := history.returned 1 h l low high call number step
  have bound := Nat.le_trans (Nat.le_of_lt lt) high
  have enter : Call pin r.state 1 h := by rw [pin_eq_pinned]; exact call
  have free : ProcessFiles.FreeTwo (r.state h).cpu.external 1 := ⟨pair.1,pair.2.1,pair.2.2.1⟩
  have other : (r.state t).cpu.GPR[0].toNat ≠ d.val := by
    intro same
    have ok : 0 ≤ (r.state t).cpu.GPR[0].toInt := by
      rw [BitVec.toInt_eq_toNat_cond,same]
      rcases List.mem_cons.mp which with two | three
      · rw [two]; decide
      · rw [List.mem_singleton.mp three]; decide
    have two := (ProcessFiles.openTwo boot (cov.mono bound) enter code free applied ok).1
    apply unused (by rw [ret]; exact ok)
    exact same.symm.trans (congrArg BitVec.toNat two)
  have after := resume h t l low lt high call (by rw [code]; decide) applied step d
  have kept := openFrame cov h t bound call raw applied d other
  exact after.trans (kept.trans (pair.empty which))

theorem scratchSteps (cov : r.Covered (k+n)) (first : FirstUser r.state k)
    (history : Files.History large r.state k (k+n)) (resume : DescriptorResume r k n)
    (frame : OpenSupport.ToolsFrame) (close : OpenSupport.CloseApplied)
    (pipe : OpenSupport.FailedPipe) : ScratchSteps r k n := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  refine ⟨?_,?_,?_,fun h l => openStep (h := h) (l := l) boot cov history resume,?_⟩
  · intro j lo hi visit d which
    have init := ProcessLaunch.topology boot first
    have initial := (FsRun.boot_fd init 1 d).1
    have zero : Transport.endpoint (1 : Fin 16).val d.val = 0 := by
      rcases List.mem_cons.mp which with e | e
      · rw [e]; rfl
      · rw [List.mem_singleton.mp e]; rfl
    rw [zero] at initial
    apply UInt16.toNat_inj.mp
    rcases Nat.eq_or_lt_of_le lo with rfl | lt
    · exact initial
    have same := frame boot (cov.mono hi) visit.1 lt first.1
      (fun t _ before => visit.2 t before)
      (fun call => (visit.2 k lt ⟨call.1,call.2.1⟩).elim)
    exact (same.index d).trans initial
  · intro h l _ hi step allowed d
    have same := frame boot (cov.mono hi) step.stop step.order step.start.1 step.away
      (by rw [pin_eq_pinned]; exact allowed)
    exact UInt16.toNat_inj.mp (same.index d)
  · intro h l lo hi step call code d
    have enter : Call pin r.state 1 h := by rw [pin_eq_pinned]; exact call
    obtain ⟨t,lt,app⟩ := closePublished boot (cov.mono hi) step enter code
    have keep := resume h t l lo lt hi call (by rw [code]; decide) app step d
    exact keep.trans (close boot (cov.mono (Nat.le_trans (Nat.le_of_lt lt) hi)) enter code app d)
  · intro h l _ hi step call code flags pair fail
    have enter : Call pin r.state 1 h := by rw [pin_eq_pinned]; exact call
    have sim := ProcessBoundary.replay (sig := r.signals) boot
    exact pipe boot (sim.covered.mp (cov.mono hi)) enter step code flags pair fail

end Harness.Proofs.ProcessWorkspace
