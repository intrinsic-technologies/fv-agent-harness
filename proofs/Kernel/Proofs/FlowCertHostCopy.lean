import Kernel.Proofs.FlowCertRomCopy
import Kernel.Proofs.FlowCertHostSites

noncomputable section

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def nameByte (i : Nat) := pinnedByte (0xd468 + i)

theorem name_rom : (List.range 16).map nameByte = "fv-agent-harness".toUTF8.data.toList := by
  decide +kernel

structure NameCall (x : View) (ret : Addr) (d : Nat) (y : View) : Prop where
  pc : y.pc = 0x206e60
  sp : y.regs[4] = 0x123fd58
  arg : y.regs[7] = bump d
  src : y.regs[6] = 0x20c468
  len : y.regs[2] = 16
  regs : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  ram : y.ram = memStore x.ram 0x123fd58 ret

structure NamePost [NetworkConfig] (x : View) (ret : Addr) (d : Nat) (y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = 0x123fd60
  regs : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  copied : Bytes y.ram d 16 nameByte
  frame : Frame (fun p => ¬ Window d 16 p ∧ ¬ Window 0x123fd50 16 p) x.ram y.ram
  image : Immutable y.ram

variable {x y : View} {ret : Addr} {d : Nat}

theorem enter2098ed (pc : x.pc = 0x2098ed) (sp : x.regs[4] = 0x123fd60) :
    NicExec.GuardCert 4 x (NameCall x 0x209901 0x1608004) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_2098ed [sp]
  apply NicExec.GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [sp]
  · simp [bump]
  · simp
  · simp
  · intro j hj keep
    simp at keep
    obtain ⟨_,_,n2,n4,n6,n7⟩ := keep
    simp [Ne.symm n2,Ne.symm n4,Ne.symm n6,Ne.symm n7]
  · simp [sp]

theorem enter209901 (pc : x.pc = 0x209901) (sp : x.regs[4] = 0x123fd60) :
    NicExec.GuardCert 4 x (NameCall x 0x209915 0x1608088) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_209901 [sp]
  apply NicExec.GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [sp]
  · simp [bump]
  · simp
  · simp
  · intro j hj keep
    simp at keep
    obtain ⟨_,_,n2,n4,n6,n7⟩ := keep
    simp [Ne.symm n2,Ne.symm n4,Ne.symm n6,Ne.symm n7]
  · simp [sp]

theorem copiedBytes {m r : Ram} {a : Addr} {f : Nat → UInt8}
    (src : ∀ i, i < 16 → peek m (a + bump i) = some (f i))
    (h : PrepCopy.Copied m r (bump d) a 16) : Bytes r d 16 f := by
  intro i hi
  rw [BitVec.ofNat_add]
  exact (h i hi).trans (by rw [src i hi]; rfl)

theorem NameCall.copy [NetworkConfig] (h : NameCall x ret d y) (image : Immutable x.ram)
    (bound : ret.toNat < 2^30) (lo : 0x1608000 ≤ d) (hi : d+16 ≤ 0x16080c4) :
    GuardPath 89 y (NamePost x ret d) := by
  have dn : (bump d).toNat = d := addr_nat (by omega)
  have stack : Inside Workspace 0x123fd50 16 := by direct_bounds
  have src : Inside inRO 0x20c468 16 := by
    refine ⟨by decide,by decide,fun p a b => ?_⟩
    simp only [BitVec.reduceToNat] at a b
    unfold inRO
    omega
  have top : Frame (fun p => ¬ Window 0x123fd58 8 p) x.ram y.ram := by
    rw [h.ram]
    exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp a b => hp ⟨a,b⟩
  have rom := image.frame (top.mono (by
    intro p hp
    unfold imm inText inRO at hp
    unfold Window
    omega))
  have caller : RomCopy.Caller 0x123fd50 ret (bump d) 0x20c468 16 y := by
    refine ⟨h.pc,h.sp,h.arg,h.src,h.len,stack,bound,?_,by decide,src,?_,?_,?_,?_⟩
    · rw [h.ram]
      exact word64_at _ 0x123fd58 _
    · intro _
      refine ⟨by omega,by omega,fun p a b => ?_⟩
      change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
      omega
    · intro _; unfold Separate; decide
    · intro _; unfold Separate; simp only [BitVec.reduceToNat]; omega
    · intro _; unfold Separate; simp only [BitVec.reduceToNat]; omega
  apply (RomCopy.memcpy caller).weaken
  intro z result
  have fr : Frame (fun p => ¬ Window d 16 p ∧ ¬ Window 0x123fd50 16 p) x.ram z.ram := by
    intro p hp
    refine (result.frame p ⟨dn.symm ▸ hp.1,?_⟩).trans (top p ?_)
    all_goals
      have off := hp.2
      unfold Window at off ⊢
      simp only [BitVec.reduceToNat]
      omega
  refine ⟨result.pc,result.sp,h.regs.trans (result.regs.mono ?_),?_,fr,?_⟩
  · intro j hj
    simp at hj ⊢
    omega
  · apply copiedBytes (a := 0x20c468) _ result.copied
    intro i hi'
    exact peek_fixed_window (r := y.ram) (a := 0x20c468) (n := 16) (by decide) (by decide)
      (fun p l u => rom p (.inr (by unfold inRO; omega)))
      (by intro j hj; unfold configurable filterOffset; omega) i hi'
  · apply image.frame
    apply fr.mono
    intro p hp
    unfold imm inText inRO at hp
    unfold Window
    omega

end Kernel.Proofs.Direct.FlowCert
