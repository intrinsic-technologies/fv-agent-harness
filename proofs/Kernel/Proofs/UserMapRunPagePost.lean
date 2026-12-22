import Kernel.Proofs.UserMapRunPageEffects

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure MapPost (s : Fin 16) (va sp ret : Addr) (x y : View) : Prop
    extends PageEffects s va sp x.ram y.ram where
  pc : y.pc = ret
  sp : y.regs[4] = sp + 8
  result : y.regs[0] = 0
  regs : KeepsRegs [0,1,2,4,6,7,8] x.regs y.regs
  mapped : Mapped y.ram s va
  tree : UserState.Tree y.ram s
  image : UserState.Image x.ram → UserState.Image y.ram
  prior : ∀ v, Small v → Mapped x.ram s v → Mapped y.ram s v
  layout : LayoutWords y.ram
  back : UserRun.SlotBacked y.ram s

variable {s : Fin 16} {va sp ret : Addr} {x y z : View} {m n : Ram}

theorem PageEffects.pages (e : PageEffects s va sp m n) :
    Frame (SlotInit.pages s) (updatedTable s va m) n :=
  e.tables.mono fun _ hp => .inl (UserState.pages_area s _ hp)

theorem PageEffects.mapped (e : PageEffects s va sp m n) (ha : Small va)
    (tree : UserState.Tree m s) : Mapped n s va := by
  refine Mapped.frame ?_ ha e.pages
  unfold updatedTable
  split
  · exact WordAt.write _ _ _
  · rename_i present
    rcases tree.leaf4K (dir va) (idx va) ha.dir_lt with empty | full
    · exact False.elim (present empty.read)
    · exact full

theorem PageEffects.tree (e : PageEffects s va sp m n) (ha : Small va)
    (tree : UserState.Tree m s) : UserState.Tree n s := by
  refine UserState.Tree.frame ?_ e.pages
  unfold updatedTable
  split
  · have := ha.dir_lt
    unfold insertPage pte frameBase
    apply tree.write (by omega)
    rw [UserState.Word,ite_eq_right (by omega)]
    right
    rw [ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · exact tree

theorem PageEffects.image (e : PageEffects s va sp m n) (ha : Small va)
    (im : UserState.Image m) : UserState.Image n := by
  refine UserState.Image.frame ?_ e.tables
  unfold updatedTable
  split
  · exact im.map4K s ha.dir_lt (idx va)
  · exact im

theorem PageEffects.prior (e : PageEffects s va sp m n) (ha : Small va)
    (v : Addr) (hv : Small v) (old : Mapped m s v) : Mapped n s v := by
  refine Mapped.frame ?_ hv e.pages
  unfold updatedTable
  split
  · exact old.install hv ha
  · exact old

theorem PageEffects.layout (e : PageEffects s va sp x.ram n)
    (h : MapCaller s va sp ret x) : LayoutWords n := by
  have := h.room
  have := h.bottom_nat
  have := h.small.frame_lo s
  have := h.small.pte_lo s
  have := count_nat s
  apply h.layout.frame
  apply e.frame.mono
  intro p hp
  unfold layoutArea Window at hp
  unfold offMap Window
  omega

theorem PageEffects.finish (e : PageEffects s va sp x.ram y.ram)
    (h : MapCaller s va sp ret x) (r : MapReturned (bottom sp) ret x y z) :
    MapPost s va sp ret x z := by
  have effects : PageEffects s va sp x.ram z.ram := r.mem.symm ▸ e
  refine ⟨effects,r.pc,?_,r.result,r.regs,effects.mapped h.small h.tree,
    effects.tree h.small h.tree,effects.image h.small,effects.prior h.small,
    effects.layout h,fun p hp => effects.keep _ (h.back p hp)⟩
  rw [r.rsp,bottom]
  bv_kernel

end Kernel.Proofs.Direct.UserMap
