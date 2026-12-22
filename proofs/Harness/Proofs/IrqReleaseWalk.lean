import Harness.Proofs.MultiTurnReplay

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent

open _root_.JobChannel.Harness Harness.Spec.Runtime
open Core (CPU)
open Pipes (Tape Checked)
open JobChannel.CoreTransfer (Signal)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n i j t : Nat} {log : Tape} {d : Pipe}
  {s z origin : CPU} {v : Low.Word} {data : Bytes} {signals rest : List Signal} {back : Bool}

theorem Pipes.Checked.appendPhysical (prev : Checked r k log i) (final : Pipes.Frames r k j)
    (effects : ∀ u, i ≤ u → u < j → Pipes.Changes r k u (log u).event)
    (quiet : ∀ u, i ≤ u → u < j → (log u).passive = true → Low.NoIssue r (k+u)) :
    Checked r k log j := by
  refine ⟨final,?_,?_⟩
  · intro u lt
    exact if h : u < i then prev.effect u h else effects u (Nat.le_of_not_gt h) lt
  · intro u lt
    exact if h : u < i then prev.privateSteps u h else quiet u (Nat.le_of_not_gt h) lt

theorem Pipes.Checked.appendWait (prev : Checked r k log i) (w : Pipes.Waits r k i j)
    (rows : WaitTape log i j) : Checked r k log j := by
  refine prev.appendPhysical w.frames ?_ (fun u lo hi _ => w.quiet u lo hi)
  intro u lo hi
  rw [rows u lo hi]
  exact (w.idle u lo hi).changes

theorem Pipes.Checked.appendSingle {evt : Pipes.Transfer} (prev : Checked r k log i)
    (step : Pipes.Single r k i t j evt) (rows : SingleTape log i t j evt) :
    Checked r k log j := by
  refine prev.appendPhysical step.tail.frames ?_ ?_
  · intro u lo hi
    by_cases eq : u = t
    · subst u
      rw [rows.2]
      exact step.event.effect
    rw [rows.1 u lo hi eq]
    by_cases pre : u < t
    · exact (step.event.pending u lo pre).changes
    · exact (step.tail.idle u (by omega) hi).changes
  · intro u lo hi _
    by_cases pre : u ≤ t
    · exact step.event.quiet u lo pre
    · exact step.tail.quiet u (by omega) hi

theorem CompiledGap.checked_irq (h : CompiledGap r k log i j) (prev : Checked r k log i) :
    Checked r k log j := by
  induction h with
  | refl => exact prev
  | wait idle rows => exact prev.appendWait idle rows
  | @other i step row =>
    obtain ⟨fr,blank⟩ := step.check prev.frames
    refine prev.appendPhysical fr ?_ ?_
    · intro u lo hi
      rw [show u = i by omega,row]
      exact blank
    · intro u lo hi active
      rw [show u = i by omega,row] at active
      contradiction
  | peer done rows => exact prev.appendSingle done rows
  | trans _ _ first last => exact last (first prev)

theorem CompiledCall.checked_irq (h : CompiledCall r k log d i s j z v data)
    (prev : Checked r k log i) : Checked r k log j := by
  cases h with
  | exchange _ ex rows =>
    refine prev.appendPhysical ex.window.frames ?_ (fun u lo hi _ => ex.quiet (k+u) (by omega) (by omega))
    intro u lo hi
    have eff := ex.stepEffect u lo hi
    split at eff
    · rename_i yes
      rw [(congrArg log yes).trans rows.2.1]
      exact eff
    · rename_i miss
      split at eff
      · rename_i yes
        rw [(congrArg log yes).trans rows.2.2]
        exact eff
      · rename_i no
        rw [rows.1 _ lo hi miss no]
        exact eff
  | write _ done rows => exact prev.appendSingle done.single rows
  | eof _ done rows => exact prev.appendWait done.idle rows
  | epipe _ done rows => exact prev.appendWait done.idle rows

theorem CompiledVisit.checked_irq
    (h : CompiledVisit r k log origin d i s signals j z rest back data)
    (prev : Checked r k log i) : Checked r k log j := by
  induction h with
  | cpu _ _ _ _ ih => exact ih prev
  | ret _ gap | wait _ gap => exact gap.checked_irq prev
  | park _ gap _ ih => exact ih (gap.checked_irq prev)
  | reply _ call _ ih => exact ih (call.checked_irq prev)

theorem CompiledWalk.extendChecked_irq (h : CompiledWalk r k log n i s signals)
    (prev : Checked r k log i) : Checked r k log n := by
  induction h with
  | done gap => exact gap.checked_irq prev
  | @step _ _ _ _ _ _ _ _ back _ _ _ _ visit _ last ih =>
    have mid := visit.checked_irq prev
    cases eq : back with
    | true => exact ih eq mid
    | false => exact (last eq).checked_irq mid

theorem CompiledWalk.checked_irq (h : CompiledWalk r k log n 0 s signals)
    (entry : Open (r.state k).cpu.external) : Checked r k log n :=
  h.extendChecked_irq ⟨⟨entry,fun _ lt => by omega⟩,fun _ lt => by omega,fun _ lt => by omega⟩

end JobChannel.HTTPS.Agent
