import Kernel.Proofs.AssemblySliceVisit
import Kernel.Proofs.BootContinuationSlice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.GrubBoot (Suffix)
open Assembly
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {s : GrubBoot.State} {source e : PlatformEnv}
  {start model x : PlatformState} {sig : SignalSchedule} {i m j l n cost : Nat}
  {up : Bool} {ip rsp entry sp : Addr}

theorem Through.trim (last : Through w s source e start model sig l) (le : i ≤ l) :
    Through w s source e start model sig i :=
  ⟨fun t h => last.context t (Nat.le_trans h le),
   fun t h => last.effects t (Nat.lt_of_lt_of_le h le),
   fun t h => last.replay t (Nat.lt_of_lt_of_le h le)⟩

def HardwareVisit (tr : TraceStates) (i m j l : Nat) (entry sp : Addr) : Prop :=
  Kernel.Proofs.Checked.FirstUser tr i ∧ (∃ u, m = i+2*u) ∧ (∃ v, j = m+1+2*v) ∧
  regRax (tr (m+1)).cpu = 31 ∧
  (∃ k t, j+203 ≤ k ∧ k+83 ≤ t ∧ t+157 ≤ l ∧ (tr k).cpu.RIP = 0x201f30 ∧
    (tr t).cpu.RIP = 0x201fc1) ∧
  SlotModel.Schedule.Parked 0 1 1 (tr l).cpu.external ∧
  ToolsReturn tr j l (Slice.callerPC (tr i)) entry sp

theorem Through.visit (last : Through w s source e start model sig l)
    (src : Assembly.User w e sig model i (traceWith e sig model i) 0)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig model) i)
    (launch : Slice.Launch w e sig model i (traceWith e sig model i) up ip rsp entry sp)
    (req : Slice.Request w e sig model up i (traceWith e sig model i) m j)
    (size : 202 ≤ cost)
    (out : Slice.Result w e sig model j 3 (Slice.callerPC (traceWith e sig model i))
      entry sp cost l (traceWith e sig model l)) :
    HardwareVisit (traceWith source sig start) i m j l entry sp := by
  obtain ⟨k,t,dispatch,save,restore,_,_,change,back,_⟩ := out.traced req.call.issued.covered
  obtain ⟨left,right⟩ := req.indices
  have earlier := req.call.le
  have atI := last.trim (i := i) (by omega)
  have done := (last.trim (i := j+1) (by omega)).sliceHardware last out
  have pc : Slice.callerPC (traceWith source sig start i) =
      Slice.callerPC (traceWith e sig model i) :=
    congrArg (fun p => BitVec.add p 7#64) (atI.context i (Nat.le_refl _)).rel.matches.pc
  refine ⟨atI.firstUser first,left,right,?_,⟨k,t,by omega,save,restore,?_,?_⟩,
    (req.parked src launch back).transfer (last.context l (Nat.le_refl _)).rel.matches.mem,?_⟩
  · obtain ⟨v,hv⟩ := right
    have regs : (traceWith source sig start (m+1)).cpu.GPR =
        (traceWith e sig model (m+1)).cpu.GPR :=
      (last.context (m+1) (by omega)).rel.matches.regs
    unfold regRax
    rw [regs]
    exact req.load.number
  · exact (last.context k (by omega)).rel.matches.pc.trans back.queued.pid.queued.answer.pc
  · exact (last.context t (by omega)).rel.matches.pc.trans change.atRestore.pc
  · rw [pc]
    exact done

end Kernel.Proofs.Direct.BootPair
