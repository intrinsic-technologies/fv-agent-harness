import Kernel.Proofs.ScheduleRunSwitch
import Kernel.Proofs.SlotModelLeaves
import Kernel.Proofs.UserStateTree
import Kernel.Proofs.BusMemoryHighLogical

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

structure HighRoot (m : Ram) (cr : Addr) : Prop where
  aligned : cr.toNat % 4096 = 0
  bound : cr.toNat + 4096 ≤ 0x2090000
  link : WordAt m (cr + 2048) 0x1a02023
  guard : ∀ i, i < 8 → Protected (cr + 2048 + BitVec.ofNat 64 i)

namespace HighRoot

variable {m n : Ram} {cr p v : Addr}

theorem boot (h : BootPT.Ready m) : HighRoot m 0x1a00000 := by
  refine ⟨by decide,by decide,h.high.1,?_⟩
  intro i hi
  apply Protected.boot
  change BootPT.used (0x1a00800 + BitVec.ofNat 64 i)
  unfold BootPT.used
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

theorem slot (s : Fin 16) (h : UserState.Tree m s) : HighRoot m (c6iMetalLayout.slotPml4 s) := by
  have e : SlotMap.cell s 0 256 = c6iMetalLayout.slotPml4 s + 2048 := by
    change c6iMetalLayout.slotPml4 s + 0#64 + 2048 = _
    rw [BitVec.add_zero]
  have bound := (SlotMap.table_geometry s (p := 0) (by decide)).2.2
  change (c6iMetalLayout.slotPml4 s + 0#64).toNat + 4096 ≤ _ at bound
  rw [BitVec.add_zero] at bound
  refine ⟨(c6iMetalLayout_valid.slotPml4InPt s).1.1,bound,?_,?_⟩
  · rw [← e]
    exact h.head (p := 0) (by decide) 256
  · rw [← e]
    exact Protected.header s (q := 0) (by decide) 256

theorem ofImage (h : UserState.Image m) (r : Schedule.Rooted m cr) : HighRoot m cr := by
  rcases r.path with rfl | ⟨i,rfl,_⟩
  · exact boot h.boot
  · exact slot i (h.slots i)

theorem frame (h : HighRoot m cr) (f : Frame Protected m n) : HighRoot n cr :=
  ⟨h.aligned,h.bound,h.link.frame f h.guard,h.guard⟩

theorem path (h : HighRoot m cr) (ht : BootPT.Ready m)
    (lo : 2^32 ≤ p.toNat) (hi : p.toNat < 2^38)
    (off : v.toNat = 0xffff800000000000 + p.toNat) : Walk.Path m cr v p := by
  obtain ⟨_,a,b,c,d,ha,ca,hb,cb,hc,cc,hd,cd,dest,_,sb,sc,sd⟩ := ht.direct lo hi off
  have e0 : Walk.slot 0x1a00000 (Walk.index v 39) = 0x1a00800 :=
    BootPT.slot_at (by decide) (by simp only [BitVec.reduceToNat]; omega)
  rw [e0] at ha
  have ea := ha.unique ht.high.1
  subst a
  have bound := h.bound
  have align := h.aligned
  have e1 : Walk.slot cr (Walk.index v 39) = cr + 2048 :=
    BootPT.slot_at (by omega) (by rw [show (cr + 2048).toNat = cr.toNat + 2048 from
      addr_sum cr 2048 (by omega)]; omega)
  refine ⟨align,0x1a02023,b,c,d,?_⟩
  rw [e1]
  refine ⟨h.link,ca,hb,cb,hc,cc,hd,cd,dest,?_,sb,sc,sd⟩
  rw [show (cr + 2048).toNat = cr.toNat + 2048 from addr_sum cr 2048 (by omega)]
  change _ ≤ 0xea600005
  omega

theorem high [inst : Bindings] {s : BusCpu} {l : Address_Translation}
    (h : Walk.Machine inst s) (root : HighRoot s.external.ram s.CR3)
    (ht : BootPT.Ready s.external.ram) (hs : Walk.Supervisor l) (access : Memory_Access_Type)
    (lo : 2^32 ≤ p.toNat) (hi : p.toNat < 2^38)
    (off : l.linear_address.toNat = 0xffff800000000000 + p.toNat) :
    (Translate l access).run s = (.ok (Walk.wb l p),s) := by
  apply Walk.translate h hs
  · exact root.path ht lo hi off
  · unfold Cache.RamAddress Cache.device
    omega

end HighRoot
end Kernel.Proofs.Direct.SlotModel
