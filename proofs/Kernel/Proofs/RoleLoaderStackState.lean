import Kernel.Proofs.RoleLoaderMapped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def StackScratch (p : Addr) :=
  Window 0x123fea0 96 p ∨ Window 0x123ff10 8 p ∨ Window 0x211c20 48 p

def StackKeep (i : Fin 16) (p : Addr) :=
  ¬ StackScratch p ∧ ¬ (c6iMetalLayout.slotRange i).contains p

structure StackState (w : InitialWorld) (r : Role) (x : View) (m : Ram) : Prop where
  data : RoleData w (r.slot.val+1) m
  args : BootArgs r m
  info : memLoad m 0x123ff08 64 = 0x123ff50
  saved : ImageSaved w r x m
  pages : StackPages r.slot 256 m
  frame : Frame (AcrossRole r.slot) x.ram m

variable {w : InitialWorld} {r : Role} {i : Fin 16} {x y : View} {p : Addr} {m n : Ram}

theorem MappedRole.state (h : MappedRole w r x y) : StackState w r x y.ram :=
  ⟨h.data,h.args,h.info,h.saved,h.pages,h.frame⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem StackKeep.low (i : Fin 16) (lo : p.toNat < 2^32)
    (free : ¬ StackScratch p) : StackKeep i p := by
  refine ⟨free,fun hit => ?_⟩
  have := UserState.slot_high (s := i) hit
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem StackKeep.pages (i : Fin 16) (h : SlotInit.pages i p) : StackKeep i p := by
  have hp := UserState.pages_area i p h
  unfold BootPT.area at hp
  exact StackKeep.low i (by omega) (by unfold StackScratch Window; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem StackKeep.shared (h : AcrossRole i p) : StackKeep i p := by
  refine ⟨?_,h.high.2⟩
  have := h.range
  unfold StackScratch Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem StackKeep.common (i : Fin 16) (h : Common p) : StackKeep i p := by
  unfold Common Area at h
  exact StackKeep.low i (by omega) (by unfold StackScratch Window; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem StackKeep.loading (i : Fin 16) (h : Registry.loadingBytes p) : StackKeep i p := by
  have := Registry.loading_bounds h
  refine StackKeep.low i (by omega) ?_
  unfold StackScratch Window
  rcases h with ⟨j,h⟩ | (⟨j,h⟩ | h) | h
  · unfold Window at h; omega
  · unfold Window at h; omega
  · omega
  · unfold Window at h; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem StackKeep.memory (h : Registry.outsideSlot i p ∨ Window 0x121ffd0 48 p) :
    StackKeep i p := by
  rcases h with h | h
  · have := Registry.slot_bounds h.1
    exact ⟨by unfold StackScratch Window; omega,h.2.2⟩
  · unfold Window at h
    exact StackKeep.low i (by omega) (by unfold StackScratch Window; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem StackKeep.args (i : Fin 16) (h : ExecArgBytes p) : StackKeep i p := by
  unfold ExecArgBytes Window at h
  exact StackKeep.low i (by omega) (by unfold StackScratch Window; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem StackKeep.saved (h : SavedImageBytes i p) : StackKeep i p := by
  have := proc_nat i
  unfold SavedImageBytes Window at h
  exact StackKeep.low i (by omega) (by unfold StackScratch Window; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem StackKeep.info (i : Fin 16) : Inside (StackKeep i) 0x123ff08 8 := by
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at lo hi
  exact StackKeep.low i (by omega) (by unfold StackScratch Window; omega)

theorem StackState.transfer (a : StackState w r x m) (f : Frame (StackKeep r.slot) m n)
    (pres : Present n) (back : UserRun.SlotBacked n r.slot) : StackState w r x n := by
  have pg : Frame (SlotInit.pages r.slot) m n := f.mono fun _ => StackKeep.pages _
  have tree := (a.data.memory.toSlotMemory.tree r.slot).frame pg
  have mem := a.data.memory.replace tree back (f.mono fun _ => StackKeep.memory)
  have rows := a.data.rows.frame (f.mono fun _ => StackKeep.loading r.slot)
  exact ⟨a.data.frame (f.mono fun _ => StackKeep.common r.slot) rows mem pres,
    a.args.frame (f.mono fun _ => StackKeep.args r.slot),
    (f.load (StackKeep.info _)).trans a.info,a.saved.frame (f.mono fun _ => StackKeep.saved),
    a.pages.frame pg,a.frame.trans (f.mono fun _ => StackKeep.shared)⟩

theorem StackState.cpu (a : StackState w r x m)
    (f : Frame (fun p => ¬ StackScratch p) m n) (pres : Present n) : StackState w r x n := by
  refine a.transfer (f.mono fun _ hp => hp.1) pres ((a.data.memory.backed r.slot).frame ?_)
  refine f.mono ?_
  intro p h
  have := UserState.slot_high (s := r.slot) h
  unfold StackScratch Window
  omega

theorem StackState.push (a : StackState w r x m) (v : Addr) :
    StackState w r x (memStore m 0x123fef8 v) := by
  refine a.cpu (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_)
    fun q hq => memStore_isSome _ _ _ q (a.data.present q hq)
  intro p hp lo hi
  simp only [BitVec.reduceToNat] at lo hi
  unfold StackScratch Window at hp
  omega

end Kernel.Proofs.Direct.RoleLoader
