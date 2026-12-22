import Kernel.Proofs.FsRunResolveSeed

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def savedArea (s p : Addr) : Prop :=
  Window (s.toNat+88) 16 p ∨ Window (s.toNat+112) 16 p ∨ Window (s.toNat+136) 56 p

def outsideWalk (x : View) (s p : Addr) : Prop :=
  ¬ Window s.toNat 184 p ∧ ¬ Window x.regs[9].toNat 61 p

structure Locals (x : View) (s ret : Addr) (m : Ram) : Prop where
  words : Words x s ret m
  name : memLoad m (s+88) 64 = x.regs[9]
  procPtr : memLoad m (s+96) 64 = x.regs[7]
  ino : memLoad m (s+112) 64 = x.regs[8]
  dir : memLoad m (s+120) 64 = x.regs[1]

variable {x y z : View} {s ret a : Addr} {m n : Ram} {cur : BitVec 32} {j : Nat}

theorem Locals.frame (h : Locals x s ret m) (st : Stack s)
    (fr : Frame (savedArea s) m n) : Locals x s ret n := by
  have lo := st.lo
  have hi := st.hi
  have eq (k : Nat) (valid : k = 88 ∨ k = 96 ∨ k = 112 ∨ k = 120) :
      memLoad n (s+bump k) 64 = memLoad m (s+bump k) 64 := by
    apply fr.load
    exact Inside.plus (by omega) (by omega) fun _ _ _ => by unfold savedArea Window; omega
  exact ⟨h.words.frame st (fr.mono fun _ hp => .inr (.inr hp)),
    (eq 88 (by decide)).trans h.name,(eq 96 (by decide)).trans h.procPtr,
    (eq 112 (by decide)).trans h.ino,(eq 120 (by decide)).trans h.dir⟩

theorem Ready.frame (r : Ready x y s cur z) (st : Stack s) (name : NameBuf x.regs[9]) :
    Frame (outsideWalk x s) y.ram z.ram := by
  have hi := st.hi
  have top := name.2
  rw [r.ram,seeded]
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp [BitVec.toNat_add]; omega
       case refine_3 => simp [outsideWalk,Window,BitVec.toNat_add]; intros; omega)

theorem Ready.locals (r : Ready x y s cur z) (c : Copied x s ret y)
    (st : Stack s) (name : NameBuf x.regs[9]) :
    Locals x s ret z.ram := by
  have hi := st.hi
  have lo := st.lo
  have top := name.2
  rw [r.ram]
  constructor
  · apply c.words.frame st
    unfold seeded
    repeat' first
      | exact Frame.refl _
      | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
         case refine_2 => simp [BitVec.toNat_add]; omega
         case refine_3 => simp [Window,BitVec.toNat_add]; intros; omega)
  all_goals
    unfold seeded
    simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only
      [word64_at,read_past,c.caller]

theorem Terminated.frame (h : Terminated m a j) (buf : Buffer a)
    (fr : Frame (Window a.toNat 256) m n) : Terminated n a j := by
  have hi := buf.2
  have bound := h.small
  have eq (k : Nat) (le : k ≤ j) : peek n (a+bump k) = peek m (a+bump k) := by
    apply fr
    unfold Window
    rw [show (a+bump k).toNat = a.toNat+k from addr_sum a k (by omega)]
    omega
  refine ⟨bound,(eq j (Nat.le_refl j)).trans h.nul,fun k lt => ?_⟩
  rw [eq k (by omega)]
  exact h.before k lt

theorem Ready.path (r : Ready x y s cur z) (st : Stack s) (name : NameBuf x.regs[9])
    (buf : Buffer x.regs[2]) (sep : Separate x.regs[2] 256 x.regs[9] 61) :
    Frame (Window x.regs[2].toNat 256) y.ram z.ram := by
  have lo := st.lo
  have endBuf := buf.2
  apply (r.frame st name).mono
  intro p h
  unfold outsideWalk Window
  unfold Window at h
  unfold Separate at sep
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
