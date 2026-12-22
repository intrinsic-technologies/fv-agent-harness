import Kernel.Proofs.FamilyVmMmapSmallFinish

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open SlotMap
open Kernel.Proofs.Direct.UserAlloc (kept brkArea)
open Kernel.Proofs.Direct.UserMap (LayoutWords layoutArea countAddr count_nat leaves)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {s : Fin 16} {x u y z w : View} {p : Addr} {m n : Ram}

theorem lowFree (hp : p.toNat < 0x123fe18) (hc : ¬ Window (countAddr s).toNat 8 p) :
    rangeFree s 0x123fea8 p := by
  have tbl := (BootPT.slot_bounds s).1
  have base := (table_geometry s (p := 3) (by decide)).1
  have cnt := count_nat s
  unfold Window at hc
  unfold rangeFree scratchFree outside leaves Window
  simp only [BitVec.reduceToNat]
  omega

theorem protectedScratch (f : Frame (fun p => ¬ Window 0x123fe18 256 p) m n) :
    Frame UserState.Protected m n :=
  f.mono fun p hp hw => by
    unfold Window at hw
    rcases hp with h | h
    · unfold BootPT.area at h; omega
    · unfold Descriptors.Area at h; omega

theorem fixStart (r : Started s 19 x u) (a : Arena s x.ram) (hp : MmapPro u y)
    (c : FixedCall u y.ram z) (rd : RangeDone s 0x123fea8 0x20b7b3 z w) : FixInv s u w.ram := by
  have sl := s.isLt
  have cn := count_nat s
  have push : Frame (fun p => ¬ Window 0x123feb8 8 p) y.ram z.ram := by
    rw [c.ram]; exact pushFrame _ _
  have low (P : Addr → Prop) (sub : ∀ p, P p → p.toNat < 0x123fe18 ∧ ¬ Window (countAddr s).toNat 8 p) :
      Frame P u.ram w.ram :=
    ((hp.frame.mono fun p h hw => by have := (sub p h).1; unfold Window at hw; omega).trans
      (push.mono fun p h hw => by have := (sub p h).1; unfold Window at hw; omega)).trans
      (rd.mem.frame.mono fun p h => lowFree (sub p h).1 (sub p h).2)
  refine ⟨(r.arena a).layout.frame (low _ fun p h => by
      unfold layoutArea Window at h; exact ⟨by omega,by unfold Window; omega⟩),
    ((hp.frame.mono fun p h => h.1.1).trans (push.mono fun p h hw => h.1.1 (by unfold Window at hw ⊢; omega))).trans
      (rd.mem.frame.mono fun p h => keptFree h.1),
    low _ fun p h => by unfold brkArea Window at h; exact ⟨by omega,by unfold Window; omega⟩,?_⟩
  have sw : StackWords u y.ram :=
    ⟨hp.proc,hp.bx,hp.r12,hp.r13,hp.r14,hp.r15,hp.bp,hp.ret⟩
  exact (sw.frame push fun q h hw => by unfold Window at h hw; omega).frame rd.mem.frame
    fun q h => by unfold Window at h; exact stackFree (by omega) (by omega)

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
