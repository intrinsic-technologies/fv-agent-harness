import Kernel.Proofs.EgressRunMacLoop
import Kernel.Proofs.EgressRunMac

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PacketFilter
open Direct.IngressFilter (cfgPtr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def AddressAt (m : Ram) (j : Nat) (mac : MacAddr) : Prop :=
  ∀ k < 6, peek m (cfgPtr + bump (j+k)) = some (PacketFilter.byteAt mac.toBytes k)

def Template (m : Ram) : Prop :=
  ∀ i < 22, (i < 6 ∨ 12 ≤ i) →
    peek m (cfgPtr + bump i) = some (atPhysical (0x20c3c0 + bump i))

variable {m r : Ram} {mac : MacAddr} {s : Side} {x : View} {f : ByteArray} {cfg : FilterConfig}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k j : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem filter_cell {i : Nat} (hi : i < 22) : Window 0x62a9c0 22 (cfgPtr + bump i) := by
  unfold Window cfgPtr bump
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

theorem Template.frame (h : Template m) (keep : Frame (Window 0x62a9c0 22) m r) :
    Template r := fun i hi field => (keep _ (filter_cell hi)).trans (h i hi field)

omit [Kernel.Proofs.NetworkConfig] in
theorem AddressAt.frame (h : AddressAt m j mac) (bound : j+6 ≤ 22)
    (keep : Frame (Window 0x62a9c0 22) m r) : AddressAt r j mac :=
  fun i hi => (keep _ (filter_cell (i := j+i) (by omega))).trans (h i hi)

theorem Template.peer (h : Template m) :
    AddressAt m 0 pin.netCfg.nextHopMac := by
  intro i hi
  rw [Nat.zero_add,h i (by omega) (.inl hi)]
  exact congrArg some (routerByte ⟨i,hi⟩)

theorem adoptedAddress (h : Direct.EgressRun.Adopted w e sig b k) :
    AddressAt (traceWith e sig b k).cpu.external 6 w.deviceMac := by
  intro i hi
  rw [← bump_add,← BitVec.add_assoc]
  exact (h.history.seen (h.complete ⟨i,hi⟩)).1

omit [Kernel.Proofs.NetworkConfig] in
private theorem byte_eq (u v : UInt8) : (u.toBitVec == v.toBitVec) = (u == v) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,UInt8.toBitVec_inj]

omit [Kernel.Proofs.NetworkConfig] in
theorem AddressAt.sameByte (h : AddressAt m j mac) (f : ByteArray) (i : Nat) (hi : i < 6) :
    same m f (j+i) = (PacketFilter.byteAt f (j+i) == PacketFilter.byteAt mac.toBytes i) := by
  unfold same octet configured
  rw [memLoad_8]
  change (_ == ((peek m (cfgPtr + bump (j+i))).getD 0).toBitVec) = _
  rw [h i hi]
  exact byte_eq _ _

omit [Kernel.Proofs.NetworkConfig] in
theorem macGood_eq (h : AddressAt m s.base mac) (f : ByteArray) :
    macGood s m f = macMatchesAt f s.base mac := by
  have six (a b c d e g : Bool) :
      (if a then (if b then (if c then (if d then (if e then
        (if g then true else false) else false) else false) else false) else false) else false) =
      (a && b && c && d && e && g) := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> rfl
  have eq0 : same m f s.base = (PacketFilter.byteAt f s.base == mac.b0) := h.sameByte f 0 (by decide)
  refine (six (same m f s.base) (same m f (s.base+1)) (same m f (s.base+2))
    (same m f (s.base+3)) (same m f (s.base+4)) (same m f (s.base+5))).trans ?_
  rw [eq0,h.sameByte f 1 (by decide),h.sameByte f 2 (by decide),h.sameByte f 3 (by decide),
    h.sameByte f 4 (by decide),h.sameByte f 5 (by decide)]
  rfl

def addressCost (m : Ram) (f : ByteArray) : Nat :=
  macCost .hop m f + (if macGood .hop m f then macCost .nic m f else 0)

def addresses (cfg : FilterConfig) (f : ByteArray) : Bool :=
  macMatchesAt f 0 cfg.nextHopMac && macMatchesAt f 6 cfg.nicMac

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
