import Kernel.Proofs.UserMapRunUnmapPlan

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {x y : View} {s : Fin 16} {bp ret : Addr}

theorem UnmapCaller.current_eq (_h : UnmapCaller s bp ret x) (mt : Matches x y) :
    current y.ram s = current x.ram s := by
  unfold current
  rw [mt.mem.load (n := 32) current_input]

theorem UnmapCaller.cost_eq (h : UnmapCaller s bp ret x) (mt : Matches x y) :
    unmapCost y.ram s = unmapCost x.ram s := by
  unfold unmapCost
  rw [h.current_eq mt]

theorem UnmapCaller.matches (h : UnmapCaller s bp ret x) (mt : Matches x y) :
    UnmapCaller s bp ret y := by
  refine ⟨⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],by rw [mt.regs,h.proc],h.lo,h.hi,
    h.root.frame mt.mem (field_inputs (a := 0x20d120) s (by decide) (by decide)).byte⟩,
    ?_,h.target,(mt.mem.load h.returnWord).trans h.fetch,?_⟩
  · intro p hp j
    have area := SlotInit.cell_valid s (p := p) (by omega) j
    exact (h.head p hp j).frame mt.mem (area.mono (Q := Inputs) fun _ hp => .inl hp).byte
  · intro cur
    rw [h.current_eq mt] at cur
    exact (mt.mem.load (cr3_input s)).trans (h.rootField cur)

end Kernel.Proofs.Direct.UserMap
