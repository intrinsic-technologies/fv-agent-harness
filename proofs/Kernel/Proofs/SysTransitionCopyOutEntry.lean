import Kernel.Proofs.FsRunChannels
import Kernel.Proofs.HighCert

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {k : Nat} {o r : StepObs} {z : Bool} {D : Addr → Prop} {x : View}

def RxOut (v : Addr) : Prop :=
  ¬ (enaRxBufBase ≤ v.toNat ∧ v.toNat < enaRxBufBase + enaRxBufPoolSize)

def RxSafe (a : PlatformState) : Prop :=
  a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc ∨ RxOut (regRdx a.cpu)

theorem receiveCopy_of_safe {s : TraceStates} {stores : Nat → List (BitVec 64 × UInt8)}
    {covered : Nat → Prop} (h : RxSafe (s k)) :
    Transport.receiveCopy FsRun.lm pin s k stores covered := by
  intro _ rip lo hi
  rcases h with pc | out
  · exact (pc rip).elim
  · exact (out ⟨lo,hi⟩).elim

omit [Kernel.Proofs.NetworkConfig] in
theorem entry_rxSafe (mt : HighCert.Matches D x (view b))
    (h : x.pc ≠ FsRun.lm.rxCopyEntryPc ∨ RxOut x.regs[2]) : RxSafe b := by
  rcases h with pc | out
  · exact .inl fun eq => pc (mt.pc.symm.trans eq)
  · right
    have eq : (view b).regs[2] = x.regs[2] := by rw [mt.regs]
    change RxOut (view b).regs[2]
    rw [eq]
    exact out

omit [Kernel.Proofs.NetworkConfig] in
theorem rxOut_of_bounds {v : Addr}
    (h : v.toNat < enaRxBufBase ∨ enaRxBufBase + enaRxBufPoolSize ≤ v.toNat) : RxOut v := by
  intro ⟨lo,hi⟩
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem rxOut_low {v : Addr} (h : v.toNat < 0x1610000) : RxOut v :=
  rxOut_of_bounds (.inl (by unfold enaRxBufBase enaDmaBase; omega))

end Kernel.Proofs.Direct.SlotModel.SysTransition
