import Kernel.Spec.GrubBoot.State

namespace Kernel.Proofs.Direct.PrepPlan
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.Platform
open Kernel.Spec.Execution
open Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {e : PlatformEnv} {h : Hardware} {sig : SignalSchedule} {a : Option AsyncSignal}
variable {s t : GrubBoot.State} {after : X86.State Ram} {p : Pci}

def cpuResult (e : PlatformEnv) (h : Hardware) (a : Option AsyncSignal)
    (s : GrubBoot.State) : Option (StepResult Ram) :=
  letI := GrubBoot.bindings e h s.pci s.index
  X86.Machine.step (raiseCpuSignal a s.cpu)

def pciResult (h : Hardware) (s : GrubBoot.State) (after : X86.State Ram) : Option Pci :=
  let n := s.cpu.traceEventsRev.length
  transaction h s.pci (extractNewPortReads n after.traceEventsRev)
    (extractNewPortWrites n after.traceEventsRev)

structure Move (e : PlatformEnv) (h : Hardware) (a : Option AsyncSignal)
    (s t : GrubBoot.State) : Prop where
  active : terminal s = false
  cpu : cpuResult e h a s = some (.next t.cpu)
  pci : pciResult h s t.cpu = some t.pci
  index : t.index = s.index + 1

theorem raised_trace (a : Option AsyncSignal) (cpu : X86.State Ram) :
    (raiseCpuSignal a cpu).traceEventsRev = cpu.traceEventsRev := by
  rcases a with _ | (_ | _) <;> rfl

theorem step_terminal (done : terminal s = true) :
    GrubBoot.step e h sig s = some s := by
  unfold GrubBoot.step
  rw [ite_eq_left done]

private def commit (h : Hardware) (s : GrubBoot.State) :
    Option (StepResult Ram) → Option GrubBoot.State
  | some (.next after) => (pciResult h s after).map fun p =>
      { cpu := after, pci := p, index := s.index + 1 }
  | _ => none

private theorem step_active (active : terminal s = false) :
    GrubBoot.step e h sig s = commit h s (cpuResult e h (sig s.index) s) := by
  unfold GrubBoot.step
  rw [ite_eq_right (by simp [active])]
  dsimp only
  rw [raised_trace]
  rfl

theorem Move.step (m : Move e h (sig s.index) s t) : GrubBoot.step e h sig s = some t := by
  rw [step_active m.active,m.cpu,commit,m.pci,Option.map_some]
  rw [← m.index]

theorem Move.ofStep (active : terminal s = false) (actual : GrubBoot.step e h sig s = some t) :
    Move e h (sig s.index) s t := by
  rw [step_active active] at actual
  generalize cpu : cpuResult e h (sig s.index) s = result at actual
  cases result with
  | none => contradiction
  | some result =>
    cases result with
    | ended | failed => contradiction
    | next after =>
      rw [commit] at actual
      generalize pci : pciResult h s after = out at actual
      cases out with
      | none => contradiction
      | some p =>
        rw [Option.map_some] at actual
        cases Option.some.inj actual
        exact ⟨active,cpu,pci,rfl⟩

theorem Move.next (active : terminal s = false)
    (cpu : letI := GrubBoot.bindings e h s.pci s.index
           X86.Machine.step (raiseCpuSignal a s.cpu) = some (.next after))
    (pci : transaction h s.pci
      (extractNewPortReads s.cpu.traceEventsRev.length after.traceEventsRev)
      (extractNewPortWrites s.cpu.traceEventsRev.length after.traceEventsRev) = some p) :
    Move e h a s { cpu := after, pci := p, index := s.index + 1 } :=
  ⟨active,cpu,pci,rfl⟩

theorem Move.noPort (active : terminal s = false)
    (cpu : letI := GrubBoot.bindings e h s.pci s.index
           X86.Machine.step (raiseCpuSignal a s.cpu) = some (.next after))
    (reads : extractNewPortReads s.cpu.traceEventsRev.length after.traceEventsRev = [])
    (writes : extractNewPortWrites s.cpu.traceEventsRev.length after.traceEventsRev = []) :
    Move e h a s { cpu := after, pci := s.pci, index := s.index + 1 } := by
  apply Move.next active cpu
  rw [reads,writes]
  rfl

end Kernel.Proofs.Direct.PrepPlan
