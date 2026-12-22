import Kernel.Proofs.DirectBytes
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.Ramfs
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 460000

structure KeyNode (m : Ram) : Prop where
  id : memLoad m 0x226bb0 64 = 3
  modeUid : memLoad m 0x226bc0 64 = 0x8100
  parent : memLoad m 0x226bc8 32 = 1
  nlink : memLoad m 0x226bcc 32 = 1
  name : Bytes m 0x226bd8 9 (fun i => fixedAt (bump (0x20c000+i)))
  nul : memLoad m 0x226be1 8 = 0

variable {m n : Ram}

theorem KeyNode.frame (h : KeyNode m)
    (f : Frame (fun p => Window 0x226bb0 104 p ∧ ¬ Window 0x226bb8 8 p) m n) :
    KeyNode n := by
  refine ⟨(f.load (n := 64) ?_).trans h.id, (f.load (n := 64) ?_).trans h.modeUid,
    (f.load (n := 32) ?_).trans h.parent, (f.load (n := 32) ?_).trans h.nlink,
    h.name.frame f (by decide) ?_, (f.load (n := 8) ?_).trans h.nul⟩
  all_goals simp [Inside,Window]; intros; omega

def keyStores (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore m 0x226bb0 3#64)
    0x4292e0 4#64) 0x226bc0 0x8100#64) 0x226bc8 1#32) 0x226bcc 1#32

theorem keyStores_frame (m : Ram) :
    Frame (fun p => ¬ Window 0x226bb0 8 p ∧ ¬ Window 0x226bc0 16 p ∧
      ¬ Window 0x4292e0 8 p) m (keyStores m) := by
  unfold keyStores
  repeat' first
    | exact Frame.refl _
    | refine Frame.afterWrite _ _ _ ?_ (by decide) (by simp [Window] <;> intros <;> omega)

theorem keyStoredNext (f : Frame (fun p => ¬ Window 0x226bd8 9 p) (keyStores m) n) :
    memLoad n 0x4292e0 64 = 4 := by
  rw [f.load (a := 0x4292e0) (n := 64) (by simp [Inside,Window]; intros; omega)]
  direct_readback [keyStores]

private theorem keySizeZero (h : Bytes m 0x226bb0 0x2068 (fun _ => 0)) :
    memLoad m 0x226bb8 64 = 0 := by
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  change memByte m (BitVec.ofNat 64 (0x226bb0+8) + BitVec.ofNat 64 i) = _
  rw [← BitVec.ofNat_add,Nat.add_assoc]
  have byte : memByte m (BitVec.ofNat 64 (0x226bb0+(8+i))) = 0 :=
    congrArg (fun v : Option UInt8 => v.getD 0) (h (8+i) (by omega))
  rw [byte]
  simp [storedByte]

theorem keyInstalled (h : Bytes m 0x226bb0 0x2068 (fun _ => 0))
    (name : Bytes n 0x226bd8 9 (fun i => fixedAt (bump (0x20c000+i))))
    (f : Frame (fun p => ¬ Window 0x226bd8 9 p) (keyStores m) n) :
    let r := memStore n 0x226be1 0#8
    KeyNode r ∧ memLoad r 0x226bb8 64 = 0 ∧ Bytes r 0x226c18 8192 (fun _ => 0) ∧
      memLoad r 0x4292e0 64 = 4 := by
  have z : Frame (fun p => ¬ Window 0x226be1 1 p) n (memStore n 0x226be1 0#8) :=
    away n 0x226be1 0#8 (by decide) fun _ w disjoint => disjoint w
  have g : Frame (fun p => ¬ Window 0x226bd8 10 p) (keyStores m) (memStore n 0x226be1 0#8) := by
    refine (f.mono ?_).trans (z.mono ?_)
    all_goals unfold Window; intros; omega
  have ptr : Bytes m 0x226c18 8192 (fun _ => 0) := by
    intro i hi
    have read := h (104+i) (by omega)
    rw [← Nat.add_assoc] at read
    exact read
  refine ⟨⟨?_,?_,?_,?_,name.frame z (by decide) ?_,?_⟩,?_,?_,?_⟩
  · rw [g.load (a := 0x226bb0) (n := 64) (by simp [Inside,Window]; intros; omega)]
    direct_readback [keyStores]
  · rw [g.load (a := 0x226bc0) (n := 64) (by simp [Inside,Window]; intros; omega)]
    direct_readback [keyStores]
  · rw [g.load (a := 0x226bc8) (n := 32) (by simp [Inside,Window]; intros; omega)]
    direct_readback [keyStores]
  · rw [g.load (a := 0x226bcc) (n := 32) (by simp [Inside,Window]; intros; omega)]
    direct_readback [keyStores]
  · unfold Window
    intros
    omega
  · exact read_back _ _ _ (by decide) (by decide)
  · rw [g.load (a := 0x226bb8) (n := 64) (by simp [Inside,Window]; intros; omega)]
    direct_readback [keyStores]
    exact keySizeZero h
  · refine (ptr.frame (keyStores_frame _) (by decide) ?_).frame g (by decide) ?_
    all_goals unfold Window; intros; omega
  · rw [read_past _ _ _ _ _ (by decide)]
    exact keyStoredNext f

end Kernel.Proofs.Direct.Ramfs
