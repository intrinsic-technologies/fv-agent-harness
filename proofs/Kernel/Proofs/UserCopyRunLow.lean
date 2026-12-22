import Kernel.Proofs.UserCopyRunSlotComplete

namespace Kernel.Proofs.Direct.SlotModel.UserCopy.Bulk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable
open Direct.UserCopy.Bulk (Buffers Result journal user)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Low (i : Fin 16) (q len s : Addr) (m : Ram) : Prop where
  tree : UserState.Tree m i
  backed : UserRun.SlotBacked m i
  area : Inside Workspace q len.toNat
  high : q.toNat+len.toNat ≤ 0x1240000
  spill : Separate (s-16) 96 q len.toNat
  present : ∀ j, j < len.toNat → (peek m (q+bump j)).isSome

variable {m : Ram} {wr : Bool} {i : Fin 16} {q len s va : Addr} {x : View}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem Low.ofPresent (tree : UserState.Tree m i) (backed : UserRun.SlotBacked m i)
    (area : Inside Workspace q len.toNat) (high : q.toNat+len.toNat ≤ 0x1240000)
    (spill : Separate (s-16) 96 q len.toNat) (present : Present m) :
    Low i q len s m :=
  ⟨tree,backed,area,high,spill,fun j hj => present _ (area.byte j hj).input⟩

theorem Low.fixed (h : Low i q len s m) (a : Addr) (ha : Window q.toNat len.toNat a) :
    ¬ Direct.UserMap.layoutArea a ∧ ¬ SlotInit.pages i a := by
  have inside := (h.area.2.2 a ha.1 ha.2).bounds
  have high := h.high
  have := (BootPT.slot_bounds i).1
  unfold Direct.UserMap.layoutArea SlotInit.pages Window
  unfold Window at ha
  omega

theorem Low.buffers (h : Low i q len s m) (D : Addr → Prop) (wr : Bool) :
    Buffers HighCert.Writable D wr i q q len s m := by
  have high := h.high
  refine ⟨h.tree,h.backed,⟨.inr ⟨rfl,h.area.mono ?_⟩,h.present⟩,?_,h.spill,?_,fun _ => h.fixed⟩
  · intro a ha
    cases wr
    · exact Or.inl ha
    · exact Or.inl ha.input
  · intro j hj dma
    unfold Direct.HighCert.Dma bump at dma
    rw [addr_sum _ _ (by omega)] at dma
    omega
  · have lo : 47*2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
    have hi : (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i ≤ 2^38 :=
      (c6iMetalLayout_slotBounds i).2.1
    unfold Separate
    omega

theorem Low.journal (h : Low i q len s m)
    (write : wr = true → ∀ a v, (c6iMetalLayout.slotRange i).contains a → J a v) :
    ∀ a v, journal wr m i va q len.toNat a v → Workspace a ∨ J a v := by
  intro a v log
  cases wr
  · change Direct.HighCopy.TxLog m i va q len.toNat a v at log
    obtain ⟨j,hj,rfl,_⟩ := log
    exact .inl (h.area.byte j hj)
  · change Direct.HighCopy.RxLog m i va q len.toNat a v at log
    obtain ⟨_,_,access,_⟩ := log
    exact .inr (write rfl a v (userByteAddress_in_slot access))

theorem outside {n : Nat} {Q : View → Prop}
    (h : HighCert.Track D (fun a v => Workspace a ∨ J a v) n x Q) :
    HighCert.Track D J n x Q := by
  induction h with
  | done h => exact .done h
  | issue site eq guard _ ih => exact .issue site eq guard ih
  | memory site eq guard log _ ih =>
    exact .memory site eq guard (fun t a v mem off => (log t a v mem off).resolve_left off) ih

theorem low (m : Ram) (wr : Bool) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {D J q s ret x}, Request m wr i va len s ret x → user (!wr) x = q →
      (len ≠ 0 → Direct.UserCopy.Access.result m wr i va len = 0 → Low i q len s x.ram) →
      (wr = true → ∀ a v, (c6iMetalLayout.slotRange i).contains a → J a v) →
      HighCert.Track D J n x (Result wr i va q len s ret x) := by
  obtain ⟨n,run⟩ := copy m wr i va len
  refine ⟨n,?_⟩
  intro D J q s ret x h eq b record
  subst q
  exact outside (run h (fun ne ok => (b ne ok).buffers D wr)
    (fun ne ok => (b ne ok).journal record))

end Kernel.Proofs.Direct.SlotModel.UserCopy.Bulk
