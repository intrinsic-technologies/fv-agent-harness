import Kernel.Proofs.NanoTimeOrigin
import Kernel.Proofs.NanoTimeBranches

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b₀ : PlatformState} {i j k l a : Nat} {u : Fin 16}
variable {x y z : View} {ip value id va : Addr} {m n : Ram} {J : Addr → UInt8 → Prop}

def Timespec (e : PlatformEnv) (k a : Nat) (u : Fin 16) (id va : Addr) (m : Ram) :=
  ∀ d, d < 16 → ∃ p, userByteAddress m u (va.toNat+d) true p ∧
    peek m p = some (timespecByte e k a id d)

inductive Status (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b₀ : PlatformState) (i k l : Nat) (u : Fin 16)
    (id va : Addr) (m n : Ram) : Addr → Prop where
  | invalid : 1 < id.toNat → Frame (c6iMetalLayout.slotRange u).contains m n →
      Status J w e sig b₀ i k l u id va m n 0xffffffffffffffea
  | fault : id.toNat ≤ 1 → ¬ Accepts m u va → Frame (c6iMetalLayout.slotRange u).contains m n →
      Status J w e sig b₀ i k l u id va m n 0xfffffffffffffff2
  | ok {a : Nat} : id.toNat ≤ 1 → Accepts m u va → i+196 ≤ a → a+30 ≤ l →
      Sample J w e sig b₀ a → Timespec e k a u id va n →
      Status J w e sig b₀ i k l u id va m n 0

theorem Status.nonblocking (h : Status J w e sig b₀ i k l u id va m n value) :
    value ≠ 0x4000000000000000 := by
  cases h <;> decide

structure Response (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b₀ : PlatformState) (i j k l : Nat) (u : Fin 16)
    (ip : Addr) (x z : View) : Prop where
  resume : Resumed (traceWith e sig b₀) j u ip z.regs[0] z
  base : ClockBase e sig b₀ k z.ram
  frame : Frame (fun p => intact 0x123fed8 p ∧ SysTransition.OutsideCall u p) x.ram z.ram
  others : ∀ v, v ≠ u → Frame (c6iMetalLayout.slotRange v).contains x.ram z.ram
  status : Status J w e sig b₀ i k l u (regRdi (traceWith e sig b₀ j).cpu)
    (regRsi (traceWith e sig b₀ j).cpu) x.ram z.ram z.regs[0]

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
