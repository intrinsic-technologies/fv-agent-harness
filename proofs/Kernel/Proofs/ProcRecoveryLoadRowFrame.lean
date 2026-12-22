import Kernel.Proofs.ProcRecoveryLoadRange
import Kernel.Proofs.ProcRecoveryLoadStatus
import Kernel.Proofs.ProcRecoveryLoadTransfer

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open UserMap Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def work (s p : Addr) := spills s p ∨ statusWords s p
def rowKeep (i : Fin 16) (s p : Addr) :=
  outside i s p ∨ (Window (s.toNat-112) 128 p ∧ ¬ work s p)

structure Delta (i : Fin 16) (s : Addr) (m table t : Ram) : Prop where
  space : Space i t
  frame : Frame (rowKeep i s) m t
  tables : Frame UserState.Protected table t
  image : UserState.Image m → UserState.Image t
  prior : ∀ va, Small va → Mapped m i va → Mapped t i va

variable {i : Fin 16} {s src info : Addr} {x : View}
  {m t u a b : Ram} {r : RoleLoader.Role} {w : InitialWorld}

theorem Delta.trans (f : Delta i s m a t) (g : Delta i s t b u) : Delta i s m b u :=
  ⟨g.space,f.frame.trans g.frame,g.tables,fun im => g.image (f.image im),
    fun va sm old => g.prior va sm (f.prior va sm old)⟩

theorem Delta.outside (f : Delta i s m a t) : Frame (Load.outside i s) m t :=
  f.frame.mono fun _ v => .inl v

theorem Change.delta (f : Change i s m a t) : Delta i s m a t :=
  ⟨f.space,f.frame.mono (fun _ hp => hp.imp_right And.left),f.tables,f.image,f.prior⟩

theorem Transfer.delta (h : Caller i s src info x) (f : Transfer i s m t)
    (sp : Space i m) (tab : Frame UserState.Protected a m) : Delta i s m a t := by
  have tables := f.tables h
  exact ⟨f.space h sp,(f.nested h).mono (fun _ hp => hp.imp_right And.left),tab.trans tables,
    fun im => im.frame tables,fun va sm old =>
      old.frame sm (tables.mono fun p hp => .inl (UserState.pages_area i p hp))⟩

theorem Caller.localTables (h : Caller i s src info x)
    (fr : Frame (fun p => ¬ Window (s.toNat-112) 120 p) m t) :
    Frame UserState.Protected m t := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  refine fr.mono ?_
  intro p hp bad
  unfold UserState.Protected BootPT.area Descriptors.Area at hp
  unfold Window at bad
  omega

theorem Space.localWrite (h : Caller i s src info x) (sp : Space i m)
    (fr : Frame (fun p => ¬ Window (s.toNat-112) 120 p) m t) : Space i t := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  refine ⟨sp.layout.frame (fr.mono ?_),
    sp.tree.frame ((h.localTables fr).mono fun p hp => .inl (UserState.pages_area i p hp)),?_⟩
  · intro p hp bad
    unfold layoutArea Window at hp
    unfold Window at bad
    omega
  · intro p hp
    have lo : 47 * 2^30 ≤ p.toNat := Nat.le_trans (c6iMetalLayout_slotBounds i).1 hp.1
    rw [fr p (by unfold Window; omega)]
    exact sp.backed p hp

theorem localDelta (h : Caller i s src info x) (sp : Space i m)
    (tab : Frame UserState.Protected a m) (fr : Frame (fun p => ¬ work s p) m t) :
    Delta i s m a t := by
  have := h.low
  have narrow : Frame (fun p => ¬ Window (s.toNat-112) 120 p) m t := by
    refine fr.mono ?_
    intro p hp bad
    unfold Window at hp
    unfold work spills statusWords Window at bad
    omega
  have tables := h.localTables narrow
  refine ⟨sp.localWrite h narrow,fr.mono ?_,tab.trans tables,fun im => im.frame tables,
    fun va sm old => old.frame sm (tables.mono fun p hp => .inl (UserState.pages_area i p hp))⟩
  intro p hp
  rcases hp with a | b
  · have := a.1
    unfold Window at this
    unfold work spills statusWords Window
    omega
  · exact b.2

theorem Caller.rowWord (h : Caller i s src info x) (k : Nat) (pos : k = 56 ∨ k = 72) :
    Inside (rowKeep i s) (s-bump k) 8 := by
  have loc := h.stackInput k (by omega)
  have := h.low
  have := h.below k (by omega)
  refine ⟨loc.1,loc.2.1,?_⟩
  intro p l u
  right
  unfold work spills statusWords Window
  omega

theorem Caller.above (h : Caller i s src info x) {p : Addr}
    (low : s.toNat+8 ≤ p.toNat) (high : p.toNat < 0x1240000) : outside i s p := by
  have := h.low
  have := count_nat i
  have := (BootPT.slot_bounds i).1
  have : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  unfold outside entries data Window
  omega

theorem Caller.belowStack (h : Caller i s src info x) {p : Addr}
    (low : 0x629580 ≤ p.toNat) (high : p.toNat < 0xe80000) : outside i s p := by
  have := h.low
  have := count_nat i
  have := (BootPT.slot_bounds i).1
  have : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  unfold outside entries data Window
  omega

theorem Caller.descriptorFrame (h : Caller i s src info x) (fr : Frame (outside i s) m t) :
    Frame (Window src.toNat 24) m t := by
  have := h.stack
  have := h.dest
  have := h.high
  refine fr.mono ?_
  intro p hp
  unfold Window at hp
  exact h.above (by omega) (by omega)

theorem Caller.moduleFrame (h : Caller i s src info x) (fr : Frame (outside i s) m t)
    (d : Source.Module w r src m) : Source.Module w r src t := by
  refine d.frame (fr.mono ?_) (h.descriptorFrame fr) h.srcRange.2.1 h.srcRange.1
  intro p hp
  have reg := RoleLoader.region_area r p hp
  unfold RoleLoader.Area at reg
  exact h.belowStack (by omega) (by omega)

end Kernel.Proofs.Direct.ProcRecovery.Load
