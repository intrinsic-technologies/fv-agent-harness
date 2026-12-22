import Kernel.Proofs.ProcessForkChildLanding
import Kernel.Proofs.ProcessForkChildReady
import Kernel.Proofs.ProcessForkWindow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open ProcessView (User Away Registers Call nr pid link)
open ProcessView.Files (Applied)
open ProcessView.Images (CopiedWindow)
open SlotModel.SysTransition (IssuedAt)
open ProcessSwitch (FetchClear)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {p q : Fin 16} {j t l : Nat}

def ChildVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (p q : Fin 16) (j t l : Nat) : Prop :=
  let s := Checked.Execution.traceWith e sig b
  Checked.Execution.CoveredPrefix e sig b l ∧ ChildStop s q t l ∧
    ∃ ip, IssuedAt w e s j p ip ∧ ForkChildReady w e sig b p q ip j t l

theorem childVisit (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (called : Call pin (traceWith e sig b) p j) (number : nr (traceWith e sig b) j = 22)
    (app : Applied (traceWith e sig b) j t) (pos : 0 < (traceWith e sig b t).cpu.GPR[0].toInt)
    (run : Transport.procField link (traceWith e sig b t) q link.procStateOff = 1)
    (ax : (pid (traceWith e sig b) t q).toNat = (traceWith e sig b t).cpu.GPR[0].toNat)
    (lt : t < l) (user : User (traceWith e sig b) l q) (away : Away (traceWith e sig b) q t l)
    (same : pid (traceWith e sig b) l q = pid (traceWith e sig b) t q) :
    ChildVisit w e sig b p q j t l := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have pre := cov.mono (Nat.le_of_lt lt)
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued boot (pre.mono app.order) called
  have dst := (ProcessBoundary.visit boot cov user).2
  have seen := dst.user.cpu.ready.slot.user.cpl
  have land := ProcessBoundary.family.work.physical.user boot (sim.covered.mp cov) seen
  have checked : Applied (Checked.Execution.traceWith e sig b) j t := by
    refine ⟨app.order,?_,?_,?_⟩
    · intro u lo hi
      rw [← sim.state (pre.mono hi)]
      exact app.kernel u lo hi
    · rw [← sim.state pre]
      exact app.pc
    intro u lo hi
    rw [← sim.state (pre.mono (Nat.le_of_lt hi))]
    exact app.first u lo hi
  unfold pid at ax same
  rw [sim.state pre] at pos run ax same
  rw [sim.state cov] at same
  have keep := land.pid.history.continuous t (Nat.le_of_lt lt)
    ⟨j,Nat.le_of_lt app.order,ent.src.user.cpu.ready.slot.user.cpl⟩ q (.inl run)
    (.inl dst.user.runnable) (congrArg UInt32.toNat same)
  refine ⟨sim.covered.mp cov,⟨?_,?_,keep⟩,_,issued.start,?_⟩
  · unfold User
    rw [← sim.state cov]
    exact user
  · intro u lo hi
    unfold User
    rw [← sim.state (cov.mono (Nat.le_of_lt hi))]
    exact away u lo hi
  refine forkChildReady ent issued ?_ checked pos run ax lt seen
  rw [← sim.state (pre.mono (Nat.le_of_lt app.order))]
  exact number

def ChildReturn (s : TraceStates) (p q : Fin 16) (j l : Nat) : Prop :=
  Registers s j l ∧ (s l).cpu.GPR[0] = 0 ∧ FetchClear (s l) ∧ CopiedWindow (s j) (s l) p q

omit [Kernel.Proofs.NetworkConfig] in
theorem ChildReturn.physical (h : ChildReturn (Checked.Execution.traceWith e sig b) p q j l)
    (sim : Refinement.Match e sig b) (cov : CoveredPrefix e sig b l) (lt : j < l) :
    ChildReturn (traceWith e sig b) p q j l := by
  have endEq := sim.state cov
  have first := sim.state (cov.mono (Nat.le_of_lt lt))
  have trap := sim.state (cov.mono (Nat.succ_le_of_lt lt))
  obtain ⟨regs,ax,clear,copy⟩ := h
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · rw [endEq,trap]
    exact regs.ip
  · rw [endEq,first]
    exact regs.flags
  · intro g hg nz
    rw [endEq,trap,first]
    exact regs.gpr g hg nz
  · rw [endEq]
    exact ax
  · rw [endEq]
    exact clear
  rw [first,endEq]
  exact copy

end Kernel.Proofs.Direct.ProcessFiles
