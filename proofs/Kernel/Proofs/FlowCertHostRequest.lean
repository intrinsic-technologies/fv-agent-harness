import Kernel.Proofs.FlowCertDmaCommand
import Kernel.Proofs.FlowCertHostStack
import Kernel.Proofs.FlowCertWire

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def hostStack (m : Ram) := memStore (hostCommandRam m) 0x123fd58 0x2099ae#64

def hostStackOutside (p : Addr) := ¬ Window 0x123fe20 64 p ∧ ¬ Window 0x123fd58 8 p

theorem hostPayloadBytes (m : Ram) : Bytes (hostCommandRam m) 0x123fe20 64 hostByte := by
  intro i hi
  unfold hostCommandRam hostByte
  have fit : 0x123fe20+i < 2^64 := by omega
  iterate 4
    rw [peekRelative _ _ _ 0x123fe20 i (by decide) (by decide) fit]
    simp only [BitVec.reduceToNat,Nat.reduceSub,Nat.reduceDiv,Nat.reduceAdd]
    split
    · rfl
  iterate 8
    rw [zeroWordAt _ _ _ (by decide),addr_nat fit]
    split
    · rfl
  simp only [BitVec.reduceToNat] at *
  omega

theorem hostStackBytes (m : Ram) : Bytes (hostStack m) 0x123fe20 64 hostByte := by
  refine (hostPayloadBytes m).frame (P := fun p => Window 0x123fe20 64 p) ?_ (by decide)
    (fun _ hp => hp)
  refine Frame.afterWrite (hostCommandRam m) 0x123fd58 0x2099ae#64 (Frame.refl _) (by decide) ?_
  intro p hp lo hi
  unfold Window at hp
  simp only [BitVec.reduceToNat] at lo hi
  omega

theorem hostStackFrame (m : Ram) : Frame hostStackOutside m (hostStack m) := by
  intro p hp
  unfold hostStackOutside Window at hp
  unfold hostStack hostCommandRam
  iterate 13
    rw [peekValue _ _ _ _ (by decide), ite_eq_right (by
      simp only [BitVec.reduceToNat]
      omega)]

structure HostCall (x y : View) : Prop where
  pc : y.pc = 0x209d70
  sp : y.regs[4] = 0x123fd58
  bp : y.regs[5] = 0x123fe80
  rdi : y.regs[7] = 0x123fe20
  rsi : y.regs[6] = 0x123fda0
  dx : y.regs[2] = 0xb2d05e00
  cx : y.regs[1] = 0x17d78400
  regs : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  ram : y.ram = hostStack x.ram

variable {x : View}

theorem hostCallGuard (sp : x.regs[4] = 0x123fd60) (bp : x.regs[5] = 0x123fe80) :
    NicExec.GuardCert 5 ⟨0x209994,x.regs,x.flags,hostCommandRam x.ram⟩ (HostCall x) := by
  guard_flow_209994 [sp,bp]
  apply NicExec.GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [sp]
  · simp [bp]
  · simp
  · simp
  · simp
  · simp
  · intro j hj keep
    simp at keep
    obtain ⟨_,n1,n2,n4,n6,n7⟩ := keep
    simp [Ne.symm n1,Ne.symm n2,Ne.symm n4,Ne.symm n6,Ne.symm n7]
  · simp [sp,hostStack]

theorem hostRequest (pc : x.pc = 0x20993e) (sp : x.regs[4] = 0x123fd60)
    (bp : x.regs[5] = 0x123fe80) : NicExec.GuardCert 17 x (HostCall x) := by
  refine (hostCommand pc bp).bind (m := 5) ?_
  rintro _ rfl
  exact hostCallGuard sp bp

end Kernel.Proofs.Direct.FlowCert
