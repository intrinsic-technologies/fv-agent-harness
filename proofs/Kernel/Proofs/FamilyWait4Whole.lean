import Kernel.Proofs.FamilyWait4CopyTrack
import Kernel.Proofs.FamilyWait4Code

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.FamilyWait4 (Stack pushRam firstZombie anySelected noneResult
  AtZombie AtFree Saved saved_push freeRam pidAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View} {S : Addr} {k : Nat}

theorem parkAway (p : Addr) (hp : ParkKeep p) : ¬ StackCopy.KStack p := by
  have := ParkKeep.bounds hp
  unfold StackCopy.KStack
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem stackCode {n : Nat} {Q : View → Prop} {z : View} (hw : valid w)
    (safe : Direct.HighCert.Protects w J) (h : StackCopy.SCert n z Q)
    (sh : Direct.HighCert.Shadow w z x) :
    TrapCode D J w e sig (WaitKc C e sig) n x (fun y => ∃ z, Q z ∧ Direct.HighCert.Shadow w z y) :=
  (ATrackT.trapCodeR (HighCert.ATrackT.ofStack (K := ParkKeep) h parkAway) sh hw safe).mono .inl

theorem codeNone (hw : valid w) (safe : Direct.HighCert.Protects w J) (stack : Stack S)
    (ip : x.pc = 0x201c50) (sp : x.regs[4] = S) (caller : Inside Inputs (x.regs[7] + 0x2b4) 4)
    (low : (memLoad (Direct.HighCert.mask w x).ram S 64).toNat < 2^30)
    (none : firstZombie (pushRam S (Direct.HighCert.mask w x)) x.regs[7] x.regs[6] 16 0 = none) :
    ∃ n, TrapCode D J w e sig (WaitKc C e sig) n x (fun y => ∃ z : View,
      Direct.FamilyWait4.Returned S (Direct.HighCert.mask w x)
        (noneResult (false || anySelected (pushRam S (Direct.HighCert.mask w x)) x.regs[7] x.regs[6]
          16 0) x.regs[1]) (pushRam S (Direct.HighCert.mask w x)) z ∧
      Direct.HighCert.Shadow w z y) :=
  ⟨_,stackCode hw safe (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FamilyWait4.bodyNone
    (x := Direct.HighCert.mask w x) stack ip sp caller low none) (Direct.HighCert.Shadow.masked w x)⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
