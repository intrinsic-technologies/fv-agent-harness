import Kernel.Proofs.ProcessSwitchServiceResume
import Kernel.Proofs.ProcessSwitchScalarReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits VisitInvariant)
open Assembly.Slice (RetryNumber)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

section
open Kernel.Proofs.Checked.Execution

theorem serviceScalarApproach {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n l : Nat} {ip : Addr}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat < 2)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m a, j < m ∧ m ≤ l ∧ Approach w e sig b m a ∧ FpHeld 0 (traceWith e sig b j) a := by
  have physical : PhysicalEntry VisitInvariant w e sig b j 0 :=
    (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
      entry).backedVisit.forgetBacking
  by_cases zero : (regRax (traceWith e sig b j).cpu).toNat = 0
  · have rd : regRax (traceWith e sig b j).cpu = 0 := BitVec.eq_of_toNat_eq zero
    obtain ⟨_,pos,plan⟩ := RunGuardCold.Fresh.VisitRead.readRepliedFp physical call rd
    exact repliedFp entry call (by rw [rd]; unfold RetryNumber; decide) pos plan lt user
  have one : (regRax (traceWith e sig b j).cpu).toNat = 1 := by omega
  have wr : regRax (traceWith e sig b j).cpu = 1 := BitVec.eq_of_toNat_eq one
  obtain ⟨_,pos,plan⟩ := RunGuardCold.Fresh.VisitWrite.writeRepliedFp physical call wr
  exact repliedFp entry call (by rw [wr]; unfold RetryNumber; decide) pos plan lt user

end

open Kernel.Spec.Execution
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k j l : Nat}

theorem serviceRegisters (boot : Booted pin w e b) (first : FirstUser (traceWith e sig b) k)
    (kj : k ≤ j) (cov : CoveredPrefix e sig b l)
    (next : ProcessView.Next (traceWith e sig b) 0 j l)
    (call : ProcessView.Call pin (traceWith e sig b) 0 j)
    (nr : ProcessView.nr (traceWith e sig b) j ∈ [0,1,25,32,33,34,35]) :
    ProcessView.Registers (traceWith e sig b) j l ∧
      ProcessView.nr (traceWith e sig b) j ∈ [0,1,32,33,34,35] := by
  have jl := next.order
  have gone : ProcessView.nr (traceWith e sig b) j ≠ 25 := by
    intro code
    have covered : CoveredPrefix e sig b (k + (l-k)) := cov.mono (by omega)
    have ended := exit boot first covered 0 j kj (by omega) call code
    exact ended l jl (by omega) next.stop next.same
  simp only [List.mem_cons,List.not_mem_nil,or_false] at nr ⊢
  rcases registerCases boot cov next call with ok | exec
  · exact ⟨ok.1,by omega⟩
  have wrong := exec.1
  omega

end Kernel.Proofs.Direct.ProcessSwitch
