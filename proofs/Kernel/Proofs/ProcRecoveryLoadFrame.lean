import Kernel.Proofs.ProcRecoveryLoadCaller
import Kernel.Proofs.UserMapRunSmall

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.PageTable
open UserMap SlotMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def entries (i : Fin 16) := Window ((c6iMetalLayout.slotPml4 i).toNat + 0x3000) 0x10000
def data (i : Fin 16) := Window (c6iMetalLayout.slotBase i).toNat 0x2000000

def outside (i : Fin 16) (s p : Addr) :=
  ¬ Window (s.toNat-256) 264 p ∧ ¬ entries i p ∧
  ¬ Window (countAddr i).toNat 8 p ∧ ¬ data i p

variable {i j : Fin 16} {s src info p va : Addr} {x y : View} {m n : Ram}

theorem entries_pages (a : entries i p) : SlotInit.pages i p := by
  unfold entries Window at a
  unfold SlotInit.pages Window
  omega

theorem pte_window (i : Fin 16) (lo : 0x100000000 ≤ va.toNat)
    (hi : va.toNat < 0x102000000) : Inside (entries i) (pte i va) 8 := by
  have small : Small va := ⟨lo,by omega⟩
  have addr := small.pte_nat i
  obtain ⟨l,u⟩ := BootPT.slot_bounds i
  unfold slotPtStride at u
  refine ⟨by omega,by omega,?_⟩
  intro p a b
  unfold entries Window
  omega

theorem page_window (i : Fin 16) (lo : 0x100000000 ≤ va.toNat)
    (hi : va.toNat < 0x102000000) {q : Addr} (hq : Window (frameBase i va).toNat 4096 q) :
    data i q := by
  have small : Small va := ⟨lo,by omega⟩
  have addr := small.frame_nat i
  unfold Window at hq
  unfold data Window
  omega

theorem table_byte (h : Caller i s src info x) (q : SlotInit.pages j p)
    (free : ¬ entries i p) : outside i s p := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have count := count_nat i
  have base : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  obtain ⟨l,u⟩ := BootPT.slot_bounds j
  unfold slotPtStride at u
  unfold SlotInit.pages Window at q
  refine ⟨?_,free,?_,?_⟩
  · unfold Window; omega
  · unfold Window; omega
  · unfold data Window; omega

theorem other_pages (h : Caller i s src info x) (frame : Frame (outside i s) m n)
    (ne : j ≠ i) : Frame (SlotInit.pages j) m n :=
  frame.mono fun _ q => table_byte h q fun a => Paging.disjoint ne q (entries_pages a)

theorem other_installed (h : Caller i s src info x) (frame : Frame (outside i s) m n)
    (ne : j ≠ i) (prior : SlotInit.Installed j m) : SlotInit.Installed j n :=
  prior.frame (other_pages h frame ne)

theorem upper_free (h : Caller i s src info x) (frame : Frame (outside i s) m n)
    (prior : SlotInit.Installed i m) (lo : 0x102000000 ≤ va.toNat)
    (hi : va.toNat < 0x104000000) : WordAt n (pte i va) 0 := by
  have small : Small va := ⟨by omega,hi⟩
  have bound : 3 + (dir va).val < 67 := by have := small.dir_lt; omega
  have old : WordAt m (pte i va) 0 := by
    have start := prior _ bound (idx va)
    have zero : initialWord i 0x1a02023 SlotInit.shared (3+(dir va).val) (idx va) = 0 := by
      simp [initialWord,nextPage,
        show 3+(dir va).val ≠ 1 by omega,show 3+(dir va).val ≠ 2 by omega]
    rw [zero] at start
    exact start
  refine old.frame frame ?_
  intro k hk
  refine table_byte h ((SlotInit.cell_inside i bound (idx va)).byte k hk) ?_
  have addr := small.pte_nat i
  obtain ⟨_,u⟩ := BootPT.slot_bounds i
  unfold slotPtStride at u
  unfold entries Window
  rw [addr_sum _ _ (by omega)]
  omega

theorem service_free (h : Caller i s src info x) (frame : Frame (outside i s) m n)
    (prior : SlotInit.Installed i m) : WordAt n (pte i 0x103ef0000) 0 :=
  upper_free h frame prior (by decide) (by decide)

end Kernel.Proofs.Direct.ProcRecovery.Load
