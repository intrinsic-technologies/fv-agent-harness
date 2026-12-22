import Kernel.Proofs.Fill

namespace Kernel.Proofs.Direct.Ramfs
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {m n : Ram}

structure WorkNode (m : Ram) : Prop where
  id : memLoad m 0x228c18 64 = 4
  size : memLoad m 0x228c20 64 = 0
  modeUid : memLoad m 0x228c28 64 = 0x2000041ed
  links : memLoad m 0x228c30 64 = 0x100000000
  name : Bytes m 0x228c40 4 (fun i => fixedAt (bump (0x20c02d+i)))
  nul : memLoad m 0x228c44 8 = 0
  pointers : Bytes m 0x228c80 8192 (fun _ => 0)

theorem WorkNode.frame (h : WorkNode m) (f : Frame (Window 0x228c18 0x2068) m n) :
    WorkNode n := by
  have area : Inside (Window 0x228c18 0x2068) 0x228c18 0x2068 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  refine ⟨(f.load (n := 64) (area.sub 0 8 (by decide))).trans h.id,
    (f.load (n := 64) (area.sub 8 8 (by decide))).trans h.size,
    (f.load (n := 64) (area.sub 16 8 (by decide))).trans h.modeUid,
    (f.load (n := 64) (area.sub 24 8 (by decide))).trans h.links,
    h.name.frame f (by decide) ?_,
    (f.load (n := 8) (area.sub 44 1 (by decide))).trans h.nul,
    h.pointers.frame f (by decide) ?_⟩
  all_goals intro p hp; unfold Window at *; omega

private theorem workZero {a count : Nat} (h : Bytes m a count (fun _ => 0))
    (off bits : Nat) (hi : off + bits / 8 ≤ count) (whole : bits % 8 = 0) :
    memLoad m (BitVec.ofNat 64 (a + off)) bits = 0 := by
  apply memLoad_eq_of_memByte whole
  intro i hi'
  rw [← BitVec.ofNat_add,Nat.add_assoc]
  have zero := congrArg (fun v : Option UInt8 => v.getD 0) (h (off+i) (by omega))
  change memByte m (BitVec.ofNat 64 (a + (off+i))) = 0 at zero
  rw [zero]
  simp [storedByte]

theorem WorkNode.ptr (h : WorkNode m) (j : Nat) (hj : j < 2048) :
    memLoad m (BitVec.ofNat 64 (0x228c80 + 4*j)) 32 = 0 :=
  workZero h.pointers _ _ (by omega) (by decide)

def workHeader (m : Ram) : Ram :=
  let m := memStore m 0x228c18 4#64
  let m := memStore m 0x4292e0 5#64
  let m := memStore m 0x228c28 0x2000041ed#64
  memStore m 0x228c30 0x100000000#64

def workPublish (m : Ram) : Ram :=
  memStore (memStore m 0x228c44 0#8) 0x4292f0 3#32

theorem workHeader_frame (m : Ram) :
    Frame (fun p => ¬ Window 0x228c18 32 p ∧ ¬ Window 0x4292e0 8 p) m (workHeader m) := by
  unfold workHeader
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_) (by decide) ?_) (by decide) ?_)
    (by decide) ?_
  all_goals simp [Window] <;> intros <;> omega

theorem workPublish_frame (m : Ram) :
    Frame (fun p => ¬ Window 0x228c44 1 p ∧ ¬ Window 0x4292f0 4 p) m (workPublish m) := by
  unfold workPublish
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_)
    (by decide) ?_
  all_goals simp [Window] <;> intros <;> omega

theorem workNode_ready (zero : Bytes m 0x228c18 0x2068 (fun _ => 0))
    (name : Bytes n 0x228c40 4 (fun i => fixedAt (bump (0x20c02d+i))))
    (f : Frame (fun p => ¬ Window 0x228c40 4 p) (workHeader m) n) :
    WorkNode (workPublish n) := by
  have size : memLoad m 0x228c20 64 = 0 := workZero zero 8 64 (by decide) (by decide)
  have area : Inside (fun p => ¬ Window 0x228c40 4 p) 0x228c18 32 := by
    refine ⟨by decide,by decide,?_⟩
    simp [Window] <;> intros <;> omega
  have ptr : Bytes m 0x228c80 8192 (fun _ => 0) := by
    intro i hi
    have hi' := zero (104+i) (by omega)
    rw [← Nat.add_assoc] at hi'
    exact hi'
  have frame : Frame (Window 0x228c80 8192) m (workPublish n) := by
    refine ((workHeader_frame m).mono ?_).trans ((f.mono ?_).trans ((workPublish_frame n).mono ?_))
    all_goals intro p hp; unfold Window at *; omega
  refine ⟨?_,?_,?_,?_,name.frame (workPublish_frame _) (by decide) ?_,?_,
    ptr.frame frame (by decide) (fun _ hp => hp)⟩
  · direct_readback [workPublish]
    refine (f.load (n := 64) (area.sub 0 8 (by decide))).trans ?_
    change memLoad (workHeader m) 0x228c18 64 = 4
    direct_readback [workHeader]
  · direct_readback [workPublish]
    refine (f.load (n := 64) (area.sub 8 8 (by decide))).trans ?_
    change memLoad (workHeader m) 0x228c20 64 = 0
    direct_readback [workHeader]
    exact size
  · direct_readback [workPublish]
    refine (f.load (n := 64) (area.sub 16 8 (by decide))).trans ?_
    change memLoad (workHeader m) 0x228c28 64 = 0x2000041ed
    direct_readback [workHeader]
  · direct_readback [workPublish]
    refine (f.load (n := 64) (area.sub 24 8 (by decide))).trans ?_
    change memLoad (workHeader m) 0x228c30 64 = 0x100000000
    direct_readback [workHeader]
  · intro p hp
    unfold Window at *
    omega
  · direct_readback [workPublish]

end Kernel.Proofs.Direct.Ramfs
