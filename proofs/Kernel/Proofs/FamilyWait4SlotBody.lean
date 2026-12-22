import Kernel.Proofs.FamilyWait4SlotCopy
import Kernel.Proofs.FamilyWait4HandlerReturns

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.FamilyWait4 (Stack pushRam firstZombie anySelected noneResult freeRam
  pidAt stateAt Selected Below)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {J : Addr → UInt8 → Prop} {x : View} {S : Addr} {i : Fin 16}

theorem waitBodyS (hw : valid w) (safe : Direct.HighCert.Protects w J) (stack : Stack S)
    (ip : x.pc = 0x201c50) (sp : x.regs[4] = S) (caller : Inside Inputs (x.regs[7] + 0x2b4) 4)
    (low : (memLoad (Direct.HighCert.mask w x).ram S 64).toNat < 2^30)
    (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (layout : Direct.UserMap.LayoutWords (Direct.HighCert.mask w x).ram)
    (tree : UserState.Tree (Direct.HighCert.mask w x).ram i)
    (backed : UserRun.SlotBacked (Direct.HighCert.mask w x).ram i)
    (present : Direct.Present (Direct.HighCert.mask w x).ram)
    (logJ : ∀ m a v, HighCopy.RxLog m i x.regs[2] (S - 52) 4 a v → J a v) (ci : C → i ≠ 0) :
    ∃ n, TrapCodeX (fun _ => False) J w e sig (WaitKcS C (fun _ => False) J w e sig) n x (fun y => ∃ z : View,
      WaitDone S (Direct.HighCert.mask w x) i z ∧ Direct.HighCert.Shadow w z y) := by
  have pfr := Direct.FamilyWait4.push_frame stack (Direct.HighCert.mask w x)
  cases hz : firstZombie (pushRam S (Direct.HighCert.mask w x)) x.regs[7] x.regs[6] 16 0 with
  | none =>
    obtain ⟨n,code⟩ := codeNoneS (C := C) (D := fun _ => False) (J := J) hw safe stack ip sp caller
      low hz
    exact ⟨n,code.weaken fun y ⟨z,r,sh⟩ => ⟨z,.inl ⟨_,r⟩,sh⟩⟩
  | some k =>
    obtain ⟨_,hk,_,z3⟩ := Direct.FamilyWait4.firstZombie_spec 16 0 k hz
    have st : stateAt (Direct.HighCert.mask w x).ram k = 3 :=
      (pfr.load (slot_notBelow stack (by omega))).symm.trans z3
    by_cases quiet : x.regs[2] = 0
    · obtain ⟨n,code⟩ := codeQuietS (C := C) (D := fun _ => False) (J := J) hw safe stack
        (by omega) ip sp caller low hz quiet
      exact ⟨n,code.weaken fun y ⟨z,r,sh⟩ => ⟨z,.inr (.inl ⟨k,_,by omega,st,r,
        pfr.mono fun _ h => h.1,backed.frame (pfr.mono fun _ hp =>
          Direct.FamilyWait4.range_away stack hp)⟩),sh⟩⟩
    · by_cases good : Direct.UserCopy.Access.result (Direct.HighCert.mask w x).ram true i
          x.regs[2] 4 = 0
      · obtain ⟨n,code⟩ := codeOkS (C := C) (J := J) hw safe stack (by omega) ip sp caller low hz
          quiet proc layout tree backed present good logJ ci
        exact ⟨n,code.weaken fun y ⟨z,⟨m,r,fm,bm⟩,sh⟩ => ⟨z,.inr (.inl ⟨k,m,by omega,st,r,fm,bm⟩),
          sh⟩⟩
      · obtain ⟨n,code⟩ := codeFailS (C := C) (J := J) hw safe stack
          (by omega) ip sp caller low hz quiet proc layout good ci
        exact ⟨n,code.weaken fun y ⟨z,⟨m,r,fm⟩,sh⟩ => ⟨z,.inr (.inr ⟨m,r,fm⟩),sh⟩⟩

theorem waitBodySlot (hw : valid w) (safe : Direct.HighCert.Protects w J) (stack : Stack S)
    (ip : x.pc = 0x201c50) (sp : x.regs[4] = S) (caller : Inside Inputs (x.regs[7] + 0x2b4) 4)
    (low : (memLoad (Direct.HighCert.mask w x).ram S 64).toNat < 2^30)
    (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (layout : Direct.UserMap.LayoutWords (Direct.HighCert.mask w x).ram)
    (tree : UserState.Tree (Direct.HighCert.mask w x).ram i)
    (backed : UserRun.SlotBacked (Direct.HighCert.mask w x).ram i)
    (present : Direct.Present (Direct.HighCert.mask w x).ram)
    (logJ : ∀ m a v, HighCopy.RxLog m i x.regs[2] (S - 52) 4 a v → J a v)
    (slot : i ≠ 0 ∨ (Kill.pidWord x.ram i = 1 ∧
      ∀ v : Fin 16, Kill.stateWord x.ram v ≠ 0 → Kill.parentWord x.ram v ≠ 1)) :
    ∃ n, TrapCodeX (fun _ => False) J w e sig (WaitKcS True (fun _ => False) J w e sig) n x
      (fun y => ∃ z : View, WaitDone S (Direct.HighCert.mask w x) i z ∧ Direct.HighCert.Shadow w z y) := by
  rcases slot with ne | ⟨pid,noChild⟩
  · exact waitBodyS (C := True) hw safe stack ip sp caller low proc layout tree backed present logJ
      fun _ => ne
  · obtain ⟨none,_⟩ := scanNoChild hw stack proc noChild pid
    obtain ⟨n,code⟩ := codeNoneS (C := True) (D := fun _ => False) (J := J) (e := e) (sig := sig)
      hw safe stack ip sp caller low none
    exact ⟨n,code.weaken fun y ⟨z,r,sh⟩ => ⟨z,.inl ⟨_,r⟩,sh⟩⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
