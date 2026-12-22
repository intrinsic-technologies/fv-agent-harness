import Kernel.Proofs.NicExecStack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {m t : Ram}
variable {x y : View}

def Fresh (m : Ram) := ∀ p, Window 0x62a9c0 48 p → peek m p = some 0

theorem Fresh.boot (hb : Booted pin w e b) : Fresh b.cpu.external := by
  intro p hp
  apply boot_bss hb
  unfold inBSS
  unfold Window at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Fresh.frame (h : Fresh m) (f : Frame (Window 0x62a9c0 48) m t) : Fresh t :=
  fun p hp => (f p hp).trans (h p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem Fresh.called (h : Fresh x.ram) (call : Called 0x208c90 0x208032 0x123ffd8 x y) :
    Fresh y.ram := by
  rw [call.ram]
  apply h.frame
  exact Frame.afterWrite _ _ _ (.refl _) (by decide) (by
    intro p hp lo hi
    unfold Window at hp
    simp only [BitVec.reduceToNat] at lo hi
    omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem Fresh.pushed (h : Fresh x.ram) (stack : Pushed x y) : Fresh y.ram := by
  rw [stack.ram]
  apply h.frame
  exact (pushed_frame x).mono (by intro p hp; unfold Window at *; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem Fresh.read (h : Fresh m) {a : Addr} {n : Nat} (sz : n % 8 = 0)
    (lo : 0x62a9c0 ≤ a.toNat) (hi : a.toNat + n / 8 ≤ 0x62a9f0) :
    memLoad m a n = 0 := by
  apply BusMemory.ValueAt.ram _ sz
  intro i lt
  have inside : Window 0x62a9c0 48 (a + BitVec.ofNat 64 i) := by
    unfold Window
    rw [addr_sum _ _ (by omega)]
    omega
  rw [h _ inside]
  simp [storedByte]

omit [Kernel.Proofs.NetworkConfig] in
theorem Fresh.result (h : Fresh m) : memLoad m 0x62a9dc 32 = 0 :=
  h.read rfl (by decide) (by decide)

structure Unposted (m : Ram) : Prop where
  online : memLoad m 0x62a9d8 32 = 0
  aq : memLoad m 0x62a9e0 16 = 0
  seq : memLoad m 0x62a9e2 16 = 0
  rx : memLoad m 0x62a9ea 16 = 0

omit [Kernel.Proofs.NetworkConfig] in
theorem Fresh.unposted (h : Fresh m) : Unposted m :=
  ⟨h.read rfl (by decide) (by decide),h.read rfl (by decide) (by decide),
    h.read rfl (by decide) (by decide),h.read rfl (by decide) (by decide)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Unposted.start (h : Unposted m) : Unposted (memStore m 0x62a9dc 1#32) := by
  constructor <;> rw [read_past _ _ _ _ _ (by decide)]
  · exact h.online
  · exact h.aq
  · exact h.seq
  · exact h.rx

omit [Kernel.Proofs.NetworkConfig] in
theorem Unposted.matchView (h : Unposted x.ram) (mt : Matches x y) : Unposted y.ram := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (mt.mem.load (a := 0x62a9d8) (n := 32) (by direct_guard [])).trans h.online
  · exact (mt.mem.load (a := 0x62a9e0) (n := 16) (by direct_guard [])).trans h.aq
  · exact (mt.mem.load (a := 0x62a9e2) (n := 16) (by direct_guard [])).trans h.seq
  · exact (mt.mem.load (a := 0x62a9ea) (n := 16) (by direct_guard [])).trans h.rx

end Kernel.Proofs.Direct.NicExec
