import Kernel.Proofs.ProcessFileBytesRetrySpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open RunGuardCold ProcessSwitch
open SlotModel.Schedule (stateWord roundSlot ParkedBytes)
open SlotModel.SysTransition (procWord SavedFrame savedFrameInside)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option backward.isDefEq.lazyWhnfCore true

theorem writeRetry (fields : RetryBindings) : WriteRetry := by
  intro w e sig b u ret idle first n flag d x t a handler scan
  dsimp only
  intro number
  let i := roundSlot first n
  have small : (procWord i x.cpu.external 14).toNat < 4 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at number
    dsimp only [i]
    omega
  obtain ⟨j,ip,jd,away,saved,excluded⟩ := scan i ⟨handler.entry.blocked,small⟩
  have dt := handler.elapsed
  have sim := ProcessBoundary.replay (sig := sig) handler.facts.boot
  have cov := sim.covered.mpr handler.facts.covered
  have atIssue := sim.state (cov.mono (show j ≤ t by omega))
  have physical : Away (Execution.traceWith e sig b) i j t := by
    intro k lo hi user
    unfold User at user
    rw [sim.state (cov.mono (Nat.le_of_lt hi))] at user
    rcases Nat.lt_or_ge k d with early | late
    · exact away k lo early user
    have tick := (handler.dispatch.traced handler.entry.facts.actual
      handler.entry.facts.covered).2.2 k late hi
    exact absurd (tick.1.1.1.priv.1.symm.trans user.1) (by decide)
  have ax : procWord i x.cpu.external 14 = (traceWith e sig b j).cpu.GPR[0] :=
    saved.words.result.read
  have bound : nr (Execution.traceWith e sig b) j < 4 := by
    unfold nr
    rw [atIssue,← ax]
    exact small
  obtain ⟨fd,slot,row⟩ := fields (ip := ip) handler jd physical bound (by
    rw [atIssue]
    exact saved)
  rw [atIssue] at fd slot row
  intro f o arg key kind
  have issued : nr (traceWith e sig b) j ∈ [1,3] := by
    unfold nr
    rw [← ax]
    exact number
  exact excluded issued ⟨f,o,fd.symm.trans arg,(slot f).symm.trans key,
    (row f o key).1.symm.trans kind⟩

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i v : Slot} {j k l : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem Blocked.before (blocked : Blocked y i)
    (frame : Frame (IssueBytes i) x.cpu.external y.cpu.external) : Blocked x i := by
  have words := frame.mono (Q := SavedFrame i) fun _ hp => .inl hp
  have kept := frame.mono (Q := ParkedBytes i) fun _ hp => .inr hp
  have ax : procWord i y.cpu.external 14 = procWord i x.cpu.external 14 :=
    words.load ((savedFrameInside i).sub (8*14) 8 (by decide))
  exact ⟨(kept.load (n := 32) (ParkedBytes.state i)).symm.trans blocked.1,by
    rw [← ax]
    exact blocked.2⟩

theorem AtScan.peers (old : AtScan w e sig b j (traceWith e sig b j))
    (ent : PhysicalEntry LiveQueueVisits w e sig b j v)
    (lo : j < k) (hi : k ≤ l) (adj : Adjacent (traceWith e sig b) j l)
    (peers : ∀ i, Blocked y i → i ≠ v ∧
      Frame (IssueBytes i) (traceWith e sig b j).cpu.external y.cpu.external) :
    AtScan w e sig b k y := by
  intro i blocked
  obtain ⟨ne,frame⟩ := peers i blocked
  obtain ⟨r,ip,early,away,saved,excluded⟩ :=
    old i (blocked.before (x := traceWith e sig b j) frame)
  refine ⟨r,ip,Nat.lt_trans early lo,?_,saved.frame frame,excluded⟩
  intro t rt tk user
  rcases Nat.lt_trichotomy t j with lt | rfl | gt
  · exact away t rt lt user
  · exact ne (Option.some.inj (user.2.symm.trans ent.src.user.cpu.ready.slot.active))
  exact adj.quiet t gt (Nat.lt_of_lt_of_le tk hi) user.1

theorem resumeAnswer (history : UserScans) (schedule : ScanBound) : ResumeAnswer := by
  intro w e sig b i v k x j ent stopped actual cov lo hi adj
  obtain ⟨⟨value,ready⟩,peers⟩ := stopped
  have old := history ready.boot ent.start.covered ent.src.user.cpu.ready.slot.user.cpl
  have scan : AtScan w e sig b k x := by
    apply old.peers ent lo hi adj
    intro p blocked
    have ne : p ≠ v := by
      rintro rfl
      exact absurd (ready.runnable.symm.trans blocked.1) (by decide)
    exact ⟨ne,peers p ne⟩
  have tail := (schedule cov adj.later (approachAnswer ready) scan hi
    (fun t kt tj => adj.quiet t (Nat.lt_of_lt_of_le lo kt) tj)).1
  exact (tail (by rw [actual]; exact ready.resources.tables.boot.fs)).2

end Kernel.Proofs.Direct.ProcessFileBytes
