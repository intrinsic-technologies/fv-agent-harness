import Kernel.Proofs.UserImageRunProgress

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open HighCert (Track)
open UserRun (SlotBacked)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

structure SmallLoop (s d : Fin 16) (x : View) (i : Nat) (y : View) : Prop
    extends SmallRegs s d i y where
  pc : y.pc = smallPc i
  progress : Progress s d x (savedSmall s d x) i y.ram

variable {s d : Fin 16} {x y z : View} {i : Nat}

theorem SmallLoop.tail (hi : i < 16384) (r : SmallRegs s d i y) (pc : y.pc = 0x20bc60)
    (p : Progress s d x (savedSmall s d x) (i+1) y.ram) :
    Cert 4 y (SmallLoop s d x (i+1)) := by
  refine (r.tail hi pc).weaken fun z post => ⟨post.2.1,post.1,?_⟩
  rw [post.2.2]
  exact p

theorem SmallLoop.hole (h : SmallLoop s d x i y) (ne : s ≠ d) (hi : i < 16384)
    (zero : WordAt x.ram (flat s 3 i) 0) : Cert 8 y (SmallLoop s d x (i+1)) := by
  let l : LeafPos := ⟨false,i,hi⟩
  have pc : y.pc = 0x20bc73 := h.pc.trans (by simp [smallPc,Nat.ne_of_lt hi])
  have w := h.progress.read ne l zero
  refine (h.toSmallRegs.test ne hi pc w 0x20bc60 (fun _ => rfl)).bind (m := 4) ?_
  rintro z ⟨ip,regs,_,ram⟩
  apply SmallLoop.tail hi regs ip
  rw [ram]
  exact Progress.hole (l := l) h.progress zero

theorem SmallLoop.mapped (h : SmallLoop s d x i y) (ne : s ≠ d) (hi : i < 16384)
    (parent : SlotBacked x.ram s) (word : WordAt x.ram (flat s 3 i) (small s i ||| 0x67#64)) :
    Track (fun _ => False) (journal d) 2593 y (SmallLoop s d x (i+1)) := by
  let l : LeafPos := ⟨false,i,hi⟩
  have pc : y.pc = 0x20bc73 := h.pc.trans (by simp [smallPc,Nat.ne_of_lt hi])
  have w := h.progress.read ne l word
  have test := h.toSmallRegs.test ne hi pc w 0x20bc86
    (fun af => ite_eq_right (by rw [small_set]; decide))
  refine (Track.ofDirect test).bind (k := 2589) ?_
  rintro z ⟨ip,regs,arg,ram⟩
  have cleared : Progress s d x (savedSmall s d x) l.rank z.ram := by
    rw [ram]
    exact Progress.clear (l := l) h.progress
  refine (regs.copy hi ip arg ne (parent.frame (cleared.source ne)) cleared.backed).bind
    (k := 4) ?_
  rintro t ⟨ip',regs',m,copy,mem⟩
  apply Track.ofDirect
  apply SmallLoop.tail hi regs' ip'
  rw [mem]
  exact Progress.install (l := l) cleared ne (small_slice s hi) (small_slice d hi)
    parent word copy (fun tree => small_install tree hi)

theorem small_loop {m : Ram} (tree : UserState.Tree m s) (ne : s ≠ d)
    (parent : SlotBacked m s) (left : Nat) (count : i+left = 16384) :
    ∃ n, ∀ x y : View, x.ram = m → SmallLoop s d x i y →
      Track (fun _ => False) (journal d) n y (SmallLoop s d x 16384) := by
  induction left generalizing i with
  | zero =>
    have eq : i = 16384 := by omega
    subst i
    exact ⟨0,fun _ _ _ h => .done h⟩
  | succ k ih =>
    have hi : i < 16384 := by omega
    obtain ⟨n,next⟩ := ih (i := i+1) (by omega)
    rcases small_leaf tree hi with zero | word
    · exact ⟨8+n,fun x _ eq h =>
        (Track.ofDirect (h.hole ne hi (eq.symm ▸ zero))).bind fun z => next x z eq⟩
    · exact ⟨2593+n,fun x _ eq h =>
        (h.mapped ne hi (eq.symm ▸ parent) (eq.symm ▸ word)).bind fun z => next x z eq⟩

structure CopyInput (s d : Fin 16) (x : View) : Prop extends Entry s d x where
  ne : s ≠ d
  parent : SlotBacked x.ram s
  child : SlotBacked x.ram d
  target : UserState.Tree x.ram d

end Kernel.Proofs.Direct.UserImage
