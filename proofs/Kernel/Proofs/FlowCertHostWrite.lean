import Kernel.Proofs.FlowCertHostStores
import Kernel.Proofs.FlowCertGuardOps
import Kernel.Proofs.FlowCertQueuePayload

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def hostFirst (m : Ram) := memStore m 0x1608000 1#32

def hostLast (m : Ram) := memStore (memStore (memStore (memStore m
  0x16080ac 0x4b000102#32) 0x16080b8 0x200#16) 0x16080ba 0x3000#16) 0x16080bc 1#16

variable {x : View} {m : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem hostArea {a : Addr} {n : Nat} (lo : 0x1608000 ≤ a.toNat)
    (hi : a.toNat+n ≤ 0x16080c4) : Inside Dma a n := by
  refine ⟨by omega,by omega,fun p l u => ?_⟩
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem hostPrefix (pc : x.pc = 0x2098e2) :
    GuardPath 1 x (fun y => y = ⟨0x2098ed,x.regs,x.flags,hostFirst x.ram⟩) := by
  apply GuardPath.atPc pc
  refine GuardPath.issue (.inr dma2098e2) rfl ?_ fun _ => .done rfl
  exact hostArea (a := 0x1608000) (n := 4) (by decide) (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem hostSuffix (pc : x.pc = 0x209915) :
    GuardPath 4 x (fun y => y = ⟨0x20993e,x.regs,x.flags,hostLast x.ram⟩) := by
  apply GuardPath.atPc pc
  refine GuardPath.issue (.inr dma209915) rfl ?_ fun _ => ?_
  · exact hostArea (a := 0x16080ac) (n := 4) (by decide) (by decide)
  refine GuardPath.issue (.inr dma209920) rfl ?_ fun _ => ?_
  · exact hostArea (a := 0x16080b8) (n := 2) (by decide) (by decide)
  refine GuardPath.issue (.inr dma20992a) rfl ?_ fun _ => ?_
  · exact hostArea (a := 0x16080ba) (n := 2) (by decide) (by decide)
  refine GuardPath.issue (.inr dma209934) rfl ?_ fun _ => .done rfl
  exact hostArea (a := 0x16080bc) (n := 2) (by decide) (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem hostFirstFrame (m : Ram) : Frame (fun p => ¬ Window 0x1608000 4 p) m (hostFirst m) :=
  Frame.afterWrite m 0x1608000 1#32 (Frame.refl _) (by decide) fun _ hp l u => hp ⟨l,u⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem hostFirstBytes (m : Ram) : Bytes (hostFirst m) 0x1608000 4 (storedByte 1#32) := by
  intro i hi
  rw [BitVec.ofNat_add]
  exact memStore_getElem?_self m 0x1608000 1#32 (by decide) i hi

theorem hostFirstImage (h : Immutable m) : Immutable (hostFirst m) := by
  apply h.frame
  apply (hostFirstFrame _).mono
  intro p hp
  unfold imm inText inRO at hp
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem hostLastFrame (m : Ram) : Frame (fun p => ¬ Window 0x16080ac 18 p) m (hostLast m) := by
  intro p hp
  unfold Window at hp
  unfold hostLast
  iterate 4
    rw [peekValue _ _ _ _ (by decide), ite_eq_right (by
      simp only [BitVec.reduceToNat]
      omega)]

structure HostWords (m : Ram) : Prop where
  version : Bytes m 0x16080ac 4 (storedByte 0x4b000102#32)
  api : Bytes m 0x16080b8 2 (storedByte 0x200#16)
  driver : Bytes m 0x16080ba 2 (storedByte 0x3000#16)
  flags : Bytes m 0x16080bc 2 (storedByte 1#16)

omit [Kernel.Proofs.NetworkConfig] in
theorem hostLastBytes (m : Ram) : HostWords (hostLast m) := by
  constructor
  all_goals intro i hi; unfold hostLast
  · iterate 3
      rw [peekValue _ _ _ _ (by decide), ite_eq_right (by
        rw [addr_nat (by omega)]
        simp only [BitVec.reduceToNat]; omega)]
    rw [BitVec.ofNat_add]
    exact memStore_getElem?_self _ 0x16080ac 0x4b000102#32 (by decide) i hi
  · iterate 2
      rw [peekValue _ _ _ _ (by decide), ite_eq_right (by
        rw [addr_nat (by omega)]
        simp only [BitVec.reduceToNat]; omega)]
    rw [BitVec.ofNat_add]
    exact memStore_getElem?_self _ 0x16080b8 0x200#16 (by decide) i hi
  · rw [peekValue _ _ _ _ (by decide), ite_eq_right (by
      rw [addr_nat (by omega)]
      simp only [BitVec.reduceToNat]; omega),BitVec.ofNat_add]
    exact memStore_getElem?_self _ 0x16080ba 0x3000#16 (by decide) i hi
  · rw [BitVec.ofNat_add]
    exact memStore_getElem?_self _ 0x16080bc 1#16 (by decide) i hi

end Kernel.Proofs.Direct.FlowCert
