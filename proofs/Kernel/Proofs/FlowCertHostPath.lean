import Kernel.Proofs.FlowCertHostWrite
import Kernel.Proofs.FlowCertHostCopy
import Kernel.Proofs.FlowCertHostRequest

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure HostData (m : Ram) : Prop extends HostWords m where
  os : Bytes m 0x1608000 4 (storedByte 1#32)
  release : Bytes m 0x1608004 16 nameByte
  kernel : Bytes m 0x1608088 16 nameByte

def hostOutside (p : Addr) :=
  ¬ Window 0x1608000 196 p ∧ ¬ Window 0x123fd50 16 p ∧ ¬ Window 0x123fe20 64 p

def firstView (x : View) : View := ⟨0x2098ed,x.regs,x.flags,hostFirst x.ram⟩
def lastView (z : View) : View := ⟨0x20993e,z.regs,z.flags,hostLast z.ram⟩

structure HostPost (x y : View) : Prop where
  pc : y.pc = 0x209d70
  sp : y.regs[4] = 0x123fd58
  bp : y.regs[5] = 0x123fe80
  rdi : y.regs[7] = 0x123fe20
  rsi : y.regs[6] = 0x123fda0
  dx : y.regs[2] = 0xb2d05e00
  cx : y.regs[1] = 0x17d78400
  regs : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  cmd : Bytes y.ram 0x123fe20 64 hostByte
  ret : WordAt y.ram 0x123fd58 0x2099ae
  host : HostData y.ram
  frame : Frame hostOutside x.ram y.ram

variable {m n : Ram} {x y z t : View}

theorem HostData.frame (h : HostData m) (fr : Frame (Window 0x1608000 196) m n) : HostData n := by
  refine ⟨⟨h.version.frame fr (by decide) ?_,h.api.frame fr (by decide) ?_,
    h.driver.frame fr (by decide) ?_,h.flags.frame fr (by decide) ?_⟩,
    h.os.frame fr (by decide) ?_,h.release.frame fr (by decide) ?_,h.kernel.frame fr (by decide) ?_⟩
  all_goals intro p hp; unfold Window at hp ⊢; omega

variable [Kernel.Proofs.NetworkConfig]

theorem hostData (a : NamePost (firstView x) 0x209901 0x1608004 y)
    (b : NamePost y 0x209915 0x1608088 z) : HostData (hostLast z.ram) := by
  have os := (hostFirstBytes x.ram).frame a.frame (by decide) (by
    intro p hp
    unfold Window at hp ⊢
    omega)
  have os' := os.frame b.frame (by decide) (by intro p hp; unfold Window at hp ⊢; omega)
  have copy := a.copied.frame b.frame (by decide) (by intro p hp; unfold Window at hp ⊢; omega)
  have fr := hostLastFrame z.ram
  refine ⟨hostLastBytes _,os'.frame fr (by decide) ?_,copy.frame fr (by decide) ?_,
    b.copied.frame fr (by decide) ?_⟩
  all_goals intro p hp; unfold Window at hp ⊢; omega

theorem hostPost (a : NamePost (firstView x) 0x209901 0x1608004 y)
    (b : NamePost y 0x209915 0x1608088 z) (c : HostCall (lastView z) t) : HostPost x t := by
  refine ⟨c.pc,c.sp,c.bp,c.rdi,c.rsi,c.dx,c.cx,a.regs.trans (b.regs.trans c.regs),?_,?_,?_,?_⟩
  · rw [c.ram]
    exact hostStackBytes _
  · rw [c.ram]
    exact WordAt.write _ _ _
  · rw [c.ram]
    apply (hostData a b).frame
    apply (hostStackFrame _).mono
    intro p hp
    unfold hostStackOutside Window
    unfold Window at hp
    omega
  · rw [c.ram]
    intro p hp
    unfold hostOutside Window at hp
    refine (hostStackFrame _ p ?_).trans ((hostLastFrame _ p ?_).trans
      ((b.frame p ?_).trans ((a.frame p ?_).trans (hostFirstFrame _ p ?_))))
    all_goals try unfold hostStackOutside
    all_goals unfold Window; omega

theorem firstName (image : Immutable x.ram) (pc : x.pc = 0x2098e2) (sp : x.regs[4] = 0x123fd60) :
    GuardPath 94 x (NamePost (firstView x) 0x209901 0x1608004) := by
  refine (hostPrefix pc).bind (m := 93) ?_
  rintro _ rfl
  refine (GuardPath.ofGuard (enter2098ed (x := firstView x) rfl sp)).bind (m := 89) ?_
  exact fun _ call => call.copy (hostFirstImage image) (by decide) (by decide) (by decide)

theorem nextName (a : NamePost (firstView x) 0x209901 0x1608004 y) :
    GuardPath 93 y (NamePost y 0x209915 0x1608088) := by
  refine (GuardPath.ofGuard (enter209901 a.pc a.sp)).bind (m := 89) ?_
  exact fun _ call => call.copy a.image (by decide) (by decide) (by decide)

theorem hostPath (image : Immutable x.ram) (pc : x.pc = 0x2098e2) (sp : x.regs[4] = 0x123fd60)
    (bp : x.regs[5] = 0x123fe80) : GuardPath 208 x (HostPost x) := by
  refine (firstName image pc sp).bind (m := 114) ?_
  intro y a
  refine (nextName a).bind (m := 21) ?_
  intro z b
  have frame := (a.regs.trans b.regs 5 (by decide) (by decide)).trans bp
  refine (hostSuffix b.pc).bind (m := 17) ?_
  rintro _ rfl
  exact (GuardPath.ofGuard (hostRequest (x := lastView z) rfl b.sp frame)).weaken fun _ => hostPost a b

end Kernel.Proofs.Direct.FlowCert
