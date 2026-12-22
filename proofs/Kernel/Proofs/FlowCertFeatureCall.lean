import Kernel.Proofs.FlowCertFeature
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure FeatureReq where
  src : Nat
  dst : Addr
  bp : Addr
  sp : Nat
  ret : Addr
  data : ByteArray

def getGroupsReq : FeatureReq := ⟨0x123fde0,0x123fd60,0x123fe80,0x123fd58,0x209b05,getGroupsBytes⟩
def setGroupsReq : FeatureReq := ⟨0x123fe20,0x123fda0,0x123fe80,0x123fd58,0x209b96,setGroupsBytes⟩
def setMtuReq : FeatureReq := ⟨0x123fe20,0x123fda0,0x123fe80,0x123fd58,0x209c16,setMtuBytes⟩
def disableReq : FeatureReq := ⟨0x123ff60,0x123fed8,0x123ffd0,0x123fe88,0x209322,disableBytes⟩

def FeatureReq.outside (q : FeatureReq) (p : Addr) :=
  ¬ Window q.src 64 p ∧ ¬ Window q.sp 8 p

structure FeatureArgs (q : FeatureReq) (x y : View) : Prop where
  pc : y.pc = 0x209d70
  sp : y.regs[4] = bump q.sp
  bp : y.regs[5] = q.bp
  rdi : y.regs[7] = bump q.src
  rsi : y.regs[6] = q.dst
  dx : y.regs[2] = 0xb2d05e00
  cx : y.regs[1] = 0x17d78400
  regs : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  flags : y.flags = x.flags

structure FeatureCall (q : FeatureReq) (x y : View) : Prop extends FeatureArgs q x y where
  cmd : Bytes y.ram q.src 64 (fun i => q.data[i]!)
  ret : WordAt y.ram (bump q.sp) q.ret
  frame : Frame q.outside x.ram y.ram

variable {x y : View} {q : FeatureReq} {m : Ram}

theorem FeatureCall.command (h : FeatureCall q x y) (j : Nat) (hj : j < 64) :
    peek y.ram (y.reg 7 + BitVec.ofNat 64 j) = some q.data[j]! := by
  have di : y.reg 7 = bump q.src := h.rdi
  rw [di,bump,← BitVec.ofNat_add]
  exact h.cmd j hj

theorem featureCall (args : FeatureArgs q x y) (ram : y.ram = memStore m (bump q.sp) q.ret)
    {op id : BitVec 8} {a b : BitVec 32} (data : q.data = featureBytes op id a b)
    (fit : q.src+64 ≤ 2^64) (sep : q.sp+8 ≤ q.src)
    (bytes : Bytes m q.src 64 (featureByte op id a b))
    (fr : Frame (fun p => ¬ Window q.src 64 p) x.ram m) : FeatureCall q x y := by
  have stack : Frame (fun p => ¬ Window q.sp 8 p) m y.ram := by
    rw [ram]
    exact away _ _ _ (by omega) (fun _ inside out => out inside)
  refine ⟨args,?_,?_,fun p hp => (stack p hp.2).trans (fr p hp.1)⟩
  · have actual := bytes.frame stack fit (by intro p hp; unfold Window at hp ⊢; omega)
    intro i hi
    simp only [data,featureBytes,tabulateGet _ hi]
    exact actual i hi
  · rw [ram]
    exact WordAt.write _ _ _

end Kernel.Proofs.Direct.FlowCert
