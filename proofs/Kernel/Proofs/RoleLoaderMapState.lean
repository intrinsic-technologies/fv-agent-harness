import Kernel.Proofs.RoleLoaderMapPages
import Kernel.Proofs.RoleLoaderStack

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def OffStackMap (i : Fin 16) (s p : Addr) :=
  ¬ Window (s.toNat-48) 88 p ∧ ¬ leaves i p ∧
  ¬ Window (countAddr i).toNat 8 p ∧ ¬ (c6iMetalLayout.slotRange i).contains p

structure StackInput (i : Fin 16) (k : Nat) (m : Ram) : Prop where
  layout : LayoutWords m
  tree : UserState.Tree m i
  back : UserRun.SlotBacked m i
  pages : StackPages i k m

structure MapState (i : Fin 16) (s info : Addr) (m : Ram) (k : Nat) (n : Ram) : Prop
    extends StackInput i k n where
  saved : memLoad n (s+24) 64 = info
  frame : Frame (OffStackMap i s) m n
  keep : ∀ p, (peek m p).isSome → (peek n p).isSome

variable {i : Fin 16} {s info ret p : Addr} {k j : Nat} {m n : Ram} {x y : View}

theorem stack_store (stack : CommitStack s) (fit : j+8 ≤ 40) (m : Ram) (v : Addr) :
    Frame (fun p => ¬ Window s.toNat 40 p) m (memStore m (s + bump j) v) := by
  have := stack.hi
  have pos : (s + bump j).toNat = s.toNat+j := addr_sum _ j (by omega)
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi
  unfold Window at hp
  omega

theorem stack_out (stack : CommitStack s) (hp : OffStackMap i s p) :
    ¬ Window s.toNat 40 p := by
  have := stack.lo
  have := hp.1
  unfold Window at this ⊢
  omega

theorem StackInput.write (h : StackInput i k m) (stack : CommitStack s)
    (fit : j+8 ≤ 40) (v : Addr) : StackInput i k (memStore m (s + bump j) v) := by
  have f := stack_store stack fit m v
  have lo := stack.lo
  have hi := stack.hi
  have pg : Frame (SlotInit.pages i) m (memStore m (s + bump j) v) := by
    refine f.mono ?_
    intro q hq
    have := (BootPT.slot_bounds i).1
    unfold SlotInit.pages Window at hq
    unfold Window
    omega
  refine ⟨h.layout.frame (f.mono ?_),h.tree.frame pg,h.back.frame (f.mono ?_),h.pages.frame pg⟩
  · intro q hq; unfold layoutArea Window at hq; unfold Window; omega
  · intro q hq; have := UserState.slot_high (s := i) hq; unfold Window; omega

theorem StackInput.save (h : StackInput i k m) (stack : CommitStack s) (info : Addr) :
    MapState i s info m k (memStore m (s+24) info) := by
  refine ⟨h.write stack (j := 24) (by decide) info,word64_at _ _ _,
    (stack_store stack (j := 24) (by decide) m info).mono fun _ => stack_out stack,
    fun q hq => memStore_isSome _ _ _ q hq⟩

theorem MapState.write (h : MapState i s info m k n) (stack : CommitStack s)
    (whereTo : j = 8 ∨ j = 32) (v : Addr) :
    MapState i s info m k (memStore n (s + bump j) v) := by
  have fit : j+8 ≤ 40 := by omega
  refine ⟨h.toStackInput.write stack fit v,?_,
    h.frame.trans ((stack_store stack fit n v).mono fun _ => stack_out stack),
    fun q hq => memStore_isSome _ _ _ q (h.keep q hq)⟩
  have := stack.hi
  have addr : (s + bump j).toNat = s.toNat+j := addr_sum _ j (by omega)
  have pos : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
  exact (read_past _ _ _ _ _ (by unfold Separate; omega)).trans h.saved

theorem stack_map_out (c : MapCaller i (stackPage k) (s+8) ret x)
    (stack : CommitStack s) (hp : OffStackMap i s p) :
    offMap i (stackPage k) (s+8) p := by
  have := stack.hi
  have pos : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
  refine ⟨?_,?_,?_,hp.2.2.1⟩
  · have := c.bottom_nat
    have := hp.1
    unfold Window at this ⊢
    omega
  · intro hit
    apply hp.2.2.2
    have bounds := c.small.frame_inside i
    unfold Window at hit
    exact ⟨Nat.le_trans bounds.2.1 hit.1,Nat.lt_of_lt_of_le hit.2 bounds.2.2⟩
  · intro hit
    apply hp.2.1
    have := c.small.pte_nat i
    have := (SlotMap.table_geometry i (p := 3) (by decide)).1
    have := c.small.2
    unfold Window at hit
    unfold leaves Window
    omega

theorem stack_info_out (c : MapCaller i (stackPage k) (s+8) ret x) (stack : CommitStack s) :
    Inside (offMap i (stackPage k) (s+8)) (s+24) 8 := by
  have := stack.lo
  have := stack.hi
  have pos : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
  have sp : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
  have := c.bottom_nat
  have := c.small.frame_lo i
  have := c.small.pte_lo i
  have := count_nat i
  refine ⟨by omega,by omega,?_⟩
  intro q lo hi
  unfold offMap Window
  omega

theorem MapState.advance (a : MapState i s info m k x.ram)
    (c : MapCaller i (stackPage k) (s+8) ret x) (stack : CommitStack s) (hk : k < 256)
    (post : MapPost i (stackPage k) (s+8) ret x y) :
    MapState i s info m (k+1) y.ram :=
  ⟨⟨post.layout,post.tree,post.back,a.pages.advance hk post⟩,
    (post.frame.load (stack_info_out c stack)).trans a.saved,
    a.frame.trans (post.frame.mono fun _ => stack_map_out c stack),
    fun q hq => post.keep q (a.keep q hq)⟩

end Kernel.Proofs.Direct.RoleLoader
