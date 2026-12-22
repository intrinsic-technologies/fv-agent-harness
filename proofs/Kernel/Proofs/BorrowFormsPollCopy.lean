import Kernel.Proofs.HighCertBulkPlan
import Kernel.Proofs.BorrowFormsPollWrite

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun (field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {i : Fin 16} {t ret r : Addr} {x y z u v : View} {m n : Ram}

def outsideWrite (t a : Addr) : Prop := ¬ Window (t.toNat-440) 96 a

def outsidePoll (i : Fin 16) (t a : Addr) : Prop :=
  pollFrame i t a ∧ ¬ (c6iMetalLayout.slotRange i).contains a

def OutputBytes (i : Fin 16) (t : Addr) (x y : View) (n : Ram) : Prop :=
  ∀ j, j < (bytes x).toNat → ∃ a, userByteAddress x.ram i ((buffer x).toNat+j) true a ∧
    peek n a = peek y.ram (t-344+bump j)

structure Written (i : Fin 16) (t ret r : Addr) (x y z : View) : Prop
    extends Returned t ret (answer (writeCode i x) r) x z where
  frame : Frame (outsidePoll i t) x.ram z.ram
  bytesOut : writeCode i x = 0 → OutputBytes i t x y z.ram
  noWrite : bytes x = 0 ∨ writeCode i x ≠ 0 → Frame (pollFrame i t) x.ram z.ram

theorem Stack.scratch_off (st : Stack t) {a : Addr} (ha : outsideWrite t a) :
    ¬ Direct.UserCopy.Bulk.scratch (t-424) a := by
  intro hit
  have := st.scratch a hit
  have := st.lo
  unfold outsideWrite Window at ha
  omega

theorem Stack.write_off (st : Stack t) {a : Addr} (ha : offStack t a) : outsideWrite t a := by
  have := st.lo
  unfold outsideWrite Window
  unfold offStack Window at ha
  omega

theorem Stack.array_off (st : Stack t) : Inside (outsideWrite t) (t-344) 256 := by
  have := st.lo
  refine ⟨st.array.1,st.array.2.1,?_⟩
  intro a ha _
  rw [st.shift344] at ha
  unfold outsideWrite Window
  omega

theorem WriteCall.spill (h : WriteCall i t r x y z) (st : Stack t) :
    Frame (outsideWrite t) y.ram z.ram := by
  rw [h.ram]
  have := st.shift352
  have := st.lo
  have := st.hi
  apply Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
  intro a ha
  unfold outsideWrite Window at ha
  omega

theorem WriteCall.output (h : WriteCall i t r x y z) (st : Stack t) (small : (count x).toNat ≤ 32)
    (tree : UserState.Tree x.ram i) (p : WritePost i t x z u) (ok : writeCode i x = 0) :
    OutputBytes i t x y u.ram := by
  intro j hj
  obtain ⟨a,map,byte⟩ := p.bytes ((h.value p).trans ok) j hj
  have len : (bytes x).toNat ≤ 256 := (bytes_bound _ small).2
  have src := h.spill st _ (st.array_off.byte j (by omega))
  exact ⟨a,(HighCert.address_pages tree h.req.frame).mp map,Eq.trans byte src⟩

theorem WriteCall.returned (h : WriteCall i t r x y z) (st : Stack t)
    (s : Scanned i t ret r x y) (small : (count x).toNat ≤ 32) (tree : UserState.Tree x.ram i)
    (p : WritePost i t x z u) (retv : Returned t ret (answer (writeCode i x) r) x v)
    (mem : v.ram = u.ram) : Written i t ret r x y v := by
  have fr : Frame (pollFrame i t) x.ram z.ram :=
    s.frame.trans ((h.spill st).mono fun _ ha => st.write_off ha.1)
  refine ⟨retv,?_,?_,?_⟩
  · rw [mem]
    exact (fr.mono fun _ ha => ha.1).trans (p.frame.mono fun _ ha =>
      ⟨st.scratch_off (st.write_off ha.1.1),ha.2⟩)
  · rw [mem]
    exact h.output st small tree p
  · intro stop
    rw [mem]
    rw [← h.value p] at stop
    exact fr.trans ((p.unchanged stop).mono fun _ ha => st.scratch_off (st.write_off ha.1))

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
