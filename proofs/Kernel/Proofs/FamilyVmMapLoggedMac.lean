import Kernel.Proofs.FamilyVmMapLoggedPage

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.UserMap
open Kernel.Proofs.Direct.HighCopy (ZeroLoop ZeroPost zero_log high_stable)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def keptMac (p : Addr) : Prop :=
  kept p ∨ Window 0x62a9c6 6 p ∨ Window 0x62a9d8 4 p

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {K : Addr → Prop} {n : Nat} {x : View} {Q : View → Prop}

theorem StoresAvoid.safe {k : Nat} {a : PlatformState} (h : StoresAvoid keptMac e sig k a) :
    NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a)) :=
  fun p v mem => ⟨fun mac => h p v mem (.inr (.inl mac)),fun flag => h p v mem (.inr (.inr flag))⟩

end Kernel.Proofs.Direct.SlotModel.HighCert
