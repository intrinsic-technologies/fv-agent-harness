import Kernel.Proofs.KeyHandoffFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {o : StepObs}

structure Since (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop where
  launch : ∃ j ≤ k, Entry w e sig b j
  stage : ramReadBytes x.cpu.external bootScratch.base bootScratch.size =
    Elf.littleEndianBytes 0 4096

theorem Entry.since (h : Entry w e sig b k) : Since w e sig b k (traceWith e sig b k) := by
  obtain ⟨_,_,_,done⟩ := h.returned
  exact ⟨⟨k,Nat.le_refl _,h⟩,done.pages.stage⟩

theorem Since.extend (h : Since w e sig b k x)
    (f : Frame bootScratch.contains x.cpu.external y.cpu.external) :
    Since w e sig b (k+1) y := by
  obtain ⟨n,le,launch⟩ := h.launch
  refine ⟨⟨n,Nat.le_succ_of_le le,launch⟩,(f.read_slice _ _ ?_).trans h.stage⟩
  exact fun _ lt => LoaderSpan.member (a := bootScratch.base) (n := 4096) (by decide) lt

structure Local (I : Invariant) : Prop where
  user : ∀ {w e sig b k x}, RunSecurity.At I w e sig b k x → Since w e sig b k x →
    x.cpu.CPL = 3 → ∃ i, UserState.OnSlot i x ∧ UserRun.Attempt w e sig k x i
  kernel : ∀ {w e sig b k x y o}, RunSecurity.At I w e sig b k x → Since w e sig b k x →
    x.cpu.CPL ≠ 3 → Edge e sig k x y o →
    Guarded e (raiseSignal (sig k) x) ∧ Frame bootScratch.contains x.cpu.external y.cpu.external

theorem Local.edge (law : Local I) (h : RunSecurity.At I w e sig b k x)
    (past : Since w e sig b k x) (edge : Edge e sig k x y o) :
    Guarded e (raiseSignal (sig k) x) ∧ Frame bootScratch.contains x.cpu.external y.cpu.external := by
  by_cases user : x.cpu.CPL = 3
  · obtain ⟨_,slot,attempt⟩ := law.user h past user
    obtain ⟨_,step,rfl,rfl⟩ := retired_iff.mp edge
    exact user_at (attempt.retired step) h slot
  · exact law.kernel h past user edge

theorem Local.since (law : Local I) (run : InductiveRun I) (boot : Startup)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (seen : ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3) :
    Since w e sig b k (traceWith e sig b k) := by
  induction k with
  | zero =>
    obtain ⟨j,le,user⟩ := seen
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact (boot.entry hb ⟨user,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩).since
  | succ k ih =>
    by_cases prior : ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3
    · have prev := cov.mono (Nat.le_succ k)
      have past := ih prev prior
      have step := next_actual (next_of_coverage (run.safe.boundary hb sig) k cov)
      exact past.extend (law.edge (RunSecurity.atTrace run hb prev) past step).2
    · obtain ⟨j,le,user⟩ := seen
      rcases Nat.lt_or_eq_of_le le with early | rfl
      · exact (prior ⟨j,Nat.le_of_lt_succ early,user⟩).elim
      exact (boot.entry hb ⟨user,fun t lt h => prior ⟨t,Nat.le_of_lt_succ lt,h⟩⟩).since

theorem Local.mapped (law : Local I) (h : RunSecurity.At I w e sig b k x)
    (past : Since w e sig b k x) (user : x.cpu.CPL = 3) :
    ∃ i, c6iMetalLayout.activeSlotOfCR3 x.cpu.CR3 = some i ∧ userMappingsConfined x i := by
  obtain ⟨i,slot,_⟩ := law.user h past user
  exact ⟨i,slot.active,slot.confined⟩

theorem Local.guarded (law : Local I) (run : InductiveRun I)
    (h : RunSecurity.At I w e sig b k (traceWith e sig b k))
    (past : Since w e sig b k (traceWith e sig b k)) (next : CoveredPrefix e sig b (k+1)) :
    Guarded e (steppedWith e sig b k) :=
  (law.edge h past (next_actual (next_of_coverage (run.safe.boundary h.boot sig) k next))).1

theorem Local.gap (law : Local I) (run : InductiveRun I)
    (h : RunSecurity.At I w e sig b k (traceWith e sig b k))
    (past : Since w e sig b k (traceWith e sig b k)) (i : Fin 16)
    (active : c6iMetalLayout.activeSlotOfCR3 (traceWith e sig b k).cpu.CR3 = some i)
    (ne : i ≠ 0) : GapIndependent e (steppedWith e sig b k) privatePage.contains := by
  have raised : c6iMetalLayout.activeSlotOfCR3 (steppedWith e sig b k).cpu.CR3 = some i := by
    change c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig k) (traceWith e sig b k)).cpu.CR3 = some i
    rw [(raised_fields _ _).2.2.2.2.2.2.2.1,active]
  by_cases user : (traceWith e sig b k).cpu.CPL = 3
  · obtain ⟨_,slot,attempt⟩ := law.user h past user
    exact user_gap attempt slot i raised ne
  · have next := covered_succ_iff.mpr ⟨h.covered,fun gap => user (gap_at_user gap)⟩
    exact (law.guarded run h past next).gap i raised ne

end Kernel.Proofs.Direct.KeyHandoff
