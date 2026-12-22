import Kernel.Proofs.PrepCertPairState
import Kernel.Proofs.PrepCertPairSites

namespace Kernel.Proofs.Direct.PrepCert.Pairs
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot PrepMemory PrepMap
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m : Ram}
variable {x : View} {i j : Nat}

def previousAbove (w : InitialWorld) (l : Loader) (i j : Nat) : Bool :=
  condHolds 3 (cmpSpec (spanLo (stackSpan l w j)) (spanHi (stackSpan l w i)))

theorem checkLo (d : Data w l e m) (hi : i < total l) (hj : j < i)
    (h : Inner w l m i j 0x20ab2b x) :
    Cert w l 2 x (Inner w l m i j (if previousAbove w l i j then 0x20ab23 else 0x20ab35)) := by
  have prev := d.scan.spans j (Nat.lt_trans hj hi)
  apply Cert.atPc h.ip
  prep_step PrepMemory.ip20ab2b.site with [Compare.form,memReg32X,h.bp,h.r9,h.r8,h.ram,ea,prev.lo]
  · exact d.lo (Nat.lt_trans hj hi)
  refine Cert.jcc ip20ab33 0x20ab23 0x20ab35 (by decide +kernel) (by decide)
    (by unfold inText; decide) (by unfold inText; decide) rfl ?_
  rw [StatusFlags.ofRFLAGS_store]
  exact .done ⟨⟨rfl,h.sp,h.bp,h.ax,h.cx,h.dx,rfl⟩,h.di,h.r8,h.r9⟩

theorem checkHi (d : Data w l e m) (hi : i < total l) (hj : j < i)
    (miss : previousAbove w l i j = false)
    (h : Inner w l m i j 0x20ab35 x) :
    Cert w l 2 x (Inner w l m i j 0x20ab23) := by
  have prev := d.scan.spans j (Nat.lt_trans hj hi)
  have top : memLoad m (spanAddr j + 4#64) 32 = spanHi (stackSpan l w j) := prev.hi
  have ok := pair_branch d.valid hi hj miss
  apply Cert.atPc h.ip
  prep_step PortCodec.cmpRelocate with [PortCodec.cmp32,Compare.form,PortCodec.regMem32,
    PortCodec.cmpBytes,h.bp,h.r9,h.di,h.ram,endEA,top]
  · exact d.hi (Nat.lt_trans hj hi)
  refine Cert.jcc ip20ab3d 0x20ab23 0x20ab3f (by decide +kernel) (by decide)
    (by unfold inText; decide) (by unfold inText; decide) rfl ?_
  rw [StatusFlags.ofRFLAGS_store]
  erw [ok]
  exact .done ⟨⟨rfl,h.sp,h.bp,h.ax,h.cx,h.dx,rfl⟩,h.di,h.r8,h.r9⟩

def compareCost (w : InitialWorld) (l : Loader) (i j : Nat) : Nat :=
  if previousAbove w l i j then 2 else 4

theorem checkPair (d : Data w l e m) (hi : i < total l) (hj : j < i)
    (h : Inner w l m i j 0x20ab2b x) :
    Cert w l (compareCost w l i j) x (Inner w l m i j 0x20ab23) := by
  have initial := checkLo d hi hj h
  unfold compareCost
  cases dir : previousAbove w l i j with
  | true =>
    rw [dir] at initial
    exact initial
  | false =>
    rw [dir] at initial
    exact initial.bind (k := 2) fun _ g => checkHi d hi hj dir g

end Kernel.Proofs.Direct.PrepCert.Pairs
