import Harness.Spec.KernelRun
import Kernel.Spec.Guarantees.ProcessView.Images
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec.Guarantees Kernel.Spec.Layout
open Harness.Spec.Runtime

namespace ProcessTools

def nonReadCalls : List Nat := [1,4,5,8,10,11,12,15,22,24,27,28,30]

def ordinaryCalls : List Nat := 0 :: nonReadCalls

def ReplayResult (r : KernelRun) (i : Fin 16) (j l : Nat) : Prop :=
  (ProcessView.Registers r.state j l ∧
    ((ProcessView.nr r.state j ∈ ordinaryCalls ∨
      (ProcessView.nr r.state j = 23 ∧ (r.state l).cpu.GPR[0] ≠ 0)) →
      ProcessView.Frame i (r.state j) (r.state l) (ProcessView.output (r.state j) i))) ∨
  (ProcessView.nr r.state j = 23 ∧ (r.state l).cpu.GPR[0] = 0)

def ReplayResume (r : KernelRun) (i : Fin 16) (j l : Nat) : Prop :=
  l = j+1 ∨
  (NmiDeliveredAt r.env r.signals r.initial j ∧ l = j+2 ∧
    ResumesAs (r.state j).cpu (r.state l).cpu ∧
    (r.state l).cpu.RFLAGS = expectedNmiSavedRflags (r.state j).cpu ∧
    ProcessView.Unchanged i (r.state j) (r.state l)) ∨
  (ProcessView.Call large r.state i j ∧ ReplayResult r i j l)

variable {r : KernelRun} {i : Fin 16} {j l : Nat}

private theorem resultOfFull (full : ProcessView.CallResume r.state i j l) :
    ReplayResult r i j l := by
  rcases full with ⟨regs,_,_,frame⟩ | ⟨num,fresh,_⟩
  · refine .inl ⟨regs,?_⟩
    intro op
    have notVm : ProcessView.nr r.state j ∉ [18,19,20] := by
      rcases op with mem | ⟨exec,_⟩
      · exact (by decide : ∀ v ∈ ordinaryCalls, v ∉ [18,19,20]) _ mem
      · rw [exec]; decide
    rw [ite_eq_right notVm] at frame
    exact frame
  exact .inr ⟨num,fresh.gpr 0 (by decide)⟩

theorem resumeOfFull (full : ProcessView.Resume large r.env r.signals r.initial i j l) :
    ReplayResume r i j l := by
  rcases full with now | interrupt | ⟨call,ret⟩
  · exact .inl now
  · exact .inr (.inl interrupt)
  exact .inr (.inr ⟨call,resultOfFull (r := r) ret⟩)

end ProcessTools

structure ToolsView (r : KernelRun) (k n : Nat) : Prop where
  launch : ProcessView.Launch r.world r.state k (k+n)
  root : ∀ i j, k ≤ j → j ≤ k+n → ProcessView.User r.state j i →
    (r.state j).cpu.CR3 = c6iMetalLayout.slotPml4 i
  backed : ∀ i j, k ≤ j → j ≤ k+n → ProcessView.User r.state j i →
    ∀ p, (c6iMetalLayout.slotRange i).contains p →
      (PhysicalMemory.read (r.state j).cpu.external p).isSome
  user : ∀ i j, k ≤ j → j < k+n → ProcessView.User r.state j i →
    ProcessView.UserStep r.env r.signals r.state i j
  resume : ∀ i j l, k ≤ j → l ≤ k+n → ProcessView.Next r.state i j l →
    ProcessTools.ReplayResume r i j l
  pipes : ∃ who, ProcessView.PipeHistory who large r.state k (k+n) ∧
    ∀ i j l p write, k ≤ j → l ≤ k+n → ProcessView.Call large r.state i j →
      ProcessView.Next r.state i j l → ProcessView.nr r.state j = ProcessView.scalar write →
      ProcessView.Endpoint r.state i j p write → ProcessView.PipeResult who large r.state k i j l p write
  exit : ∀ i j, k ≤ j → j < k+n → ProcessView.Call large r.state i j →
    ProcessView.nr r.state j = 25 → ProcessView.Exit r.state i j (k+n)

end JobChannel.HTTPS.Agent
