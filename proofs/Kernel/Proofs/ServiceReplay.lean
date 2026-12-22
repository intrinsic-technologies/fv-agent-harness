import Kernel.Proofs.ServiceOpen

namespace Kernel.Proofs.Direct.Service.Replay
open X86.Machine Kernel.Proofs.Checked.Ena
openEnaInternals
openEnaReplay
set_option autoImplicit false

variable {cfg : Config} {m : Ram}

def erase (s : Step cfg m) : Kernel.Spec.Ena.Step cfg m :=
  ⟨s.nic, s.ram, s.mmioWrites, s.txFrames, s.rxFrames, s.journalRev, s.replayed⟩

theorem byte (s : Step cfg m) (a : Nat) (v : UInt8) (c : DmaCause)
    (ha : cfg.writable (BitVec.ofNat 64 a)) :
    Physical.putByte (erase s) a v c = erase (putByte s a v c) := by
  have hw : cfg.deviceWritable (BitVec.ofNat 64 a) := ha
  unfold putByte
  rw [dite_eq_left hw]
  rfl

theorem scalar (s : Step cfg m) (a len v : Nat) (c : DmaCause)
    (ha : ∀ j < len, cfg.writable (BitVec.ofNat 64 (a+j))) :
    Physical.putField (erase s) a len v c = erase (putField s a len v c) := by
  unfold Physical.putField putField
  apply List.foldl_rel (r := fun x y => x = erase y) rfl
  rintro j hj _ t rfl
  exact byte t _ _ _ (ha j (List.mem_range.mp hj))

theorem bytes (s : Step cfg m) (a : Nat) (f : ByteArray) (c : DmaCause)
    (ha : ∀ j < f.size, cfg.writable (BitVec.ofNat 64 (a+j))) :
    Physical.putBytes (erase s) a f c = erase (putBytes s a f c) := by
  unfold Physical.putBytes putBytes
  apply List.foldl_rel (r := fun x y => x = erase y) rfl
  rintro j hj _ t rfl
  exact byte t _ _ _ (ha j (List.mem_range.mp hj))

theorem ctrl (s : Step cfg m) (u : ControllerState) :
    Physical.withCtrl (erase s) u = erase (withCtrl s u) := rfl

theorem setQueue (s : Step cfg m) (tx : Bool) (q : IoQueue) :
    Physical.withQueue (erase s) tx q = erase (withQueue s tx q) := rfl

theorem reg (s : Step cfg m) (off v : Nat) (bound : off + 4 ≤ barSize) :
    Physical.setReg (erase s) off v = erase (setReg s off v) := by
  refine scalar s _ 4 _ _ ?_
  intro i hi
  right
  have hh := cfg.inPciHole
  simp only [barSize, Kernel.Spec.Layout.enaBarSize, Kernel.Spec.Layout.enaBarLo,
    Kernel.Spec.Layout.enaBarEnd] at hh bound
  simp only [Config.bar0Range,Kernel.Spec.Layout.PhysRange.contains,
    Kernel.Spec.Layout.enaBarSize,BitVec.toNat_ofNat]
  omega

theorem nic (s : Step cfg m) : (erase s).nic = s.nic := rfl
theorem ram (s : Step cfg m) : (erase s).ram = s.ram := rfl

theorem ring {base depth stride : Nat} (h : cfg.inDma base (depth * stride) = true) :
    ringShape cfg base depth stride = ringValid cfg base depth stride := by
  simp only [ringShape,ringValid,h,Bool.and_true]

end Kernel.Proofs.Direct.Service.Replay
