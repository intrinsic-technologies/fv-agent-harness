import Kernel.Proofs.ProcRecoveryLoadMapCall
import Kernel.Proofs.UserMapRunPage

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def journal (i : Fin 16) (p : Addr) (_ : UInt8) := data i p

structure Change (i : Fin 16) (s : Addr) (m table t : Ram) : Prop where
  space : Space i t
  frame : Frame (nested i s) m t
  tables : Frame UserState.Protected table t
  image : UserState.Image m → UserState.Image t
  prior : ∀ va, Small va → Mapped m i va → Mapped t i va

variable {i : Fin 16} {s src info page stop : Addr} {x y z u : View} {m n t q r : Ram}

theorem Change.trans (a : Change i s m q n) (b : Change i s n r t) : Change i s m r t :=
  ⟨b.space,a.frame.trans b.frame,b.tables,fun im => b.image (a.image im),
    fun va small old => b.prior va small (a.prior va small old)⟩

theorem Page.pte_read (v : Page page stop) (i : Fin 16) :
    Inside UserState.Protected (pte i page) 8 :=
  (pte_window i v.low (Nat.lt_of_lt_of_le v.more v.high)).mono
    fun p hp => .inl (UserState.pages_area i p (entries_pages hp))

theorem Page.log (v : Page page stop) (i : Fin 16) (k : Nat) (hk : k < 4096) :
    journal i (frameBase i page + bump k) 0 := by
  apply page_window i v.low (Nat.lt_of_lt_of_le v.more v.high)
  have := v.small.frame_hi i
  unfold Window bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem Page.cost (v : Page page stop) (fr : Frame UserState.Protected m n) (i : Fin 16) :
    mapCost n i page = mapCost m i page := by
  rw [mapCost,mapCost,fr.load (n := 64) (v.pte_read i)]

theorem Page.updated (v : Page page stop) (fr : Frame UserState.Protected m n) (i : Fin 16) :
    Frame UserState.Protected (updatedTable i page m) (updatedTable i page n) := by
  unfold updatedTable
  rw [fr.load (n := 64) (v.pte_read i)]
  split
  · exact fr.storeBoth _ _
  · exact fr

theorem MapCall.tables (c : MapCall i s page stop y z) (h : Caller i s src info x) :
    Frame UserState.Protected y.ram z.ram := by
  rw [c.mem]
  exact h.pushTables _ _

theorem MapCall.frame (c : MapCall i s page stop y z) (h : Caller i s src info x)
    (v : Page page stop) (post : MapPost i page (s-120) 0x20634b z u) :
    Frame (nested i s) y.ram u.ram := by
  have first : Frame (nested i s) y.ram z.ram := by rw [c.mem]; exact h.pushNested _ _
  have bot := c.call.bottom_nat
  have pos : (s-120).toNat = s.toNat-120 := h.below 120 (by decide)
  have high := Nat.lt_of_lt_of_le v.more v.high
  have cell := pte_window i v.low high
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  refine first.trans (post.frame.mono ?_)
  intro p k
  rcases k with a | a
  · refine ⟨?_,fun b => a.2.2.2 (page_window i v.low high b),
      fun b => a.2.1 (cell.2.2 p b.1 b.2),a.2.2.1⟩
    have := a.1
    unfold Window at this ⊢
    omega
  · have := v.small.frame_lo i
    have := v.small.pte_lo i
    have := count_nat i
    unfold Window at a
    unfold offMap Window
    omega

theorem MapCall.change (c : MapCall i s page stop y z) (h : Caller i s src info x)
    (v : Page page stop) (fr : Frame UserState.Protected m y.ram)
    (post : MapPost i page (s-120) 0x20634b z u) :
    Change i s y.ram (updatedTable i page m) u.ram := by
  have push := c.tables h
  have pages := push.mono (fun p (k : SlotInit.pages i p) => Or.inl (UserState.pages_area i p k))
  exact ⟨⟨post.layout,post.tree,post.back⟩,c.frame h v post,
    (v.updated (fr.trans push) i).trans post.tables,fun im => post.image (im.frame push),
    fun va small old => post.prior va small (old.frame small pages)⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
