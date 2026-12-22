import Kernel.Proofs.SlotModelDispatch
import Kernel.Proofs.SlotModelRequest

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k : Nat}
  {b a : PlatformState} {ip : Addr} {s : TraceStates} {x : View}

theorem Origin.networkCert (orig : Origin s j 0 ip x)
    (svc : Transport.service lm s j)
    (raw : regRax (s j).cpu = 34 ∨ regRax (s j).cpu = 35) :
    Safe.Proof 195 x (fun z => ∃ y, Fresh 0 x y ∧ Handler y (regRax (s j).cpu).toNat 0x200cae z ∧
      z.regs[7] = 0x20d210 ∧ z.regs[6] = regRdi (s j).cpu ∧ z.regs[2] = regRsi (s j).cpu) := by
  apply AvoidCert.bind (k := 33) (LoaderBoundary.protectedOrigin orig)
  intro y h
  obtain ⟨nr,di,si,_⟩ := h.user _ orig.regs
  exact (Safe.raw_service h.toCaller orig.roles orig.entered svc orig.runnable orig.current
    (orig.guards.trans h.guards) raw nr di si).weaken fun _ post => ⟨y,h,post⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
