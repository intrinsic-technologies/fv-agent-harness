import Kernel.Proofs.NanoTimeDispatchReturn
import Kernel.Proofs.NanoTimeBulk

namespace Kernel.Proofs.Direct.NanoTime
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem nanos_value (t : Addr) :
    (nanos t 2900).toNat = t.toNat * 1000 / 2900 := by
  have lt := t.isLt
  have small : (scaledRem t 2900).toNat = t.toNat % 2900 * 1000 := by
    rw [scaledRem,BitVec.toNat_mul,BitVec.toNat_umod]
    exact Nat.mod_eq_of_lt (show t.toNat % 2900 * 1000 < 2^64 by omega)
  have big : (whole t 2900).toNat = t.toNat / 2900 * 1000 := by
    rw [whole,BitVec.toNat_mul,BitVec.toNat_udiv]
    exact Nat.mod_eq_of_lt (show t.toNat / 2900 * 1000 < 2^64 by omega)
  rw [nanos,BitVec.toNat_add,fraction,BitVec.toNat_udiv,small,big]
  change (t.toNat % 2900 * 1000 / 2900 + t.toNat / 2900 * 1000) % 2^64 = _
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end Kernel.Proofs.Direct.NanoTime

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct.NanoTime (mhz boot nanos)
open Direct.NanoTime.Sys (epoch CopyInput)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def seconds (x : View) (tick : Addr) :=
  Direct.NanoTime.Sys.sec x tick + (if selector x = 0 then epoch x.ram else 0)

def subsecond (x : View) (tick : Addr) := Direct.NanoTime.Sys.nsec x tick

def fieldByte (x : View) (tick : Addr) (k : Nat) : UInt8 :=
  if k < 8 then octet (seconds x tick) k else octet (subsecond x tick) (k-8)

theorem fields_value (x : View) (tick : Addr) (freq : mhz x.ram = 2900) :
    let ns := (tick - boot x.ram).toNat * 1000 / 2900
    (seconds x tick).toNat =
      (ns / 1000000000 + (if selector x = 0 then (epoch x.ram).toNat else 0)) % 2^64 ∧
    (subsecond x tick).toNat = ns % 1000000000 ∧ (subsecond x tick).toNat < 1000000000 := by
  dsimp only
  unfold seconds subsecond Direct.NanoTime.Sys.sec Direct.NanoTime.Sys.nsec Direct.NanoTime.Sys.ns
  rw [freq,BitVec.toNat_add,BitVec.toNat_udiv,BitVec.toNat_umod,Direct.NanoTime.nanos_value]
  refine ⟨?_,rfl,Nat.mod_lt _ (by decide)⟩
  split <;> rfl

variable {u : Fin 16} {s ret tick : Addr} {x y z : View}

theorem Selected.fields (sel : Selected u s ret x y) (src : CopyInput s ret y tick z) :
    WordAt z.ram (s+16) (seconds x tick) ∧ WordAt z.ram (s+24) (subsecond x tick) := by
  have val : Direct.NanoTime.Sys.ns y tick = Direct.NanoTime.Sys.ns x tick := by
    unfold Direct.NanoTime.Sys.ns
    rw [sel.boot,sel.freq]
  have sec := src.seconds
  have ns := src.nanos
  unfold Direct.NanoTime.Sys.secondsField Direct.NanoTime.Sys.sec at sec
  unfold Direct.NanoTime.Sys.nsec at ns
  rw [sel.id,sel.epoch,val] at sec
  rw [val] at ns
  refine ⟨?_,ns⟩
  unfold seconds Direct.NanoTime.Sys.sec
  by_cases hz : selector x = 0
  · rw [ite_eq_left hz] at sec ⊢
    exact sec
  · rw [ite_eq_right hz] at sec ⊢
    simpa using sec

theorem Selected.bytes (sel : Selected u s ret x y) (src : CopyInput s ret y tick z)
    (k : Nat) (hk : k < 16) :
    peek z.ram (s+16+bump k) = some (fieldByte x tick k) := by
  obtain ⟨a,b⟩ := sel.fields src
  unfold fieldByte
  split
  · exact a k (by assumption)
  · have off : s+16+bump k = s+24+bump (k-8) := by
      change s+bump 16+bump k = s+bump 24+bump (k-8)
      rw [BitVec.add_assoc,BitVec.add_assoc,bump_add,bump_add,
        show 16 + k = 24 + (k-8) by omega]
    rw [off]
    exact b (k-8) (by omega)

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
