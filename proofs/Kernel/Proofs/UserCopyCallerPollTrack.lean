import Kernel.Proofs.UserCopyCallerOut
import Kernel.Proofs.UserCopyCallerReplay
import Kernel.Proofs.FamilyVectorsPollTracksSlot
import Kernel.Proofs.VisitPollFreshNonzero

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec
set_option autoImplicit false

variable {x : View} {Q R : View → Prop} {n m : Nat}

theorem SCertU.pweaken (h : SCertU n x Q) (f : ∀ y, Q y → R y) : SCertU n x R :=
  SCertU.bind (m := 0) h fun y hy => .done (f y hy)

theorem SCertU.pbacked (h : SCertU n x Q) :
    SCertU n x (fun y => Q y ∧ Direct.HighCert.Backing x.ram y.ram) := by
  induction h with
  | done q => exact .done ⟨q,fun _ hp => hp⟩
  | @issue _ u _ _ op site ip g stores tm _ ih =>
    exact .issue site ip g stores tm fun sample => (ih sample).pweaken fun _ r =>
      ⟨r.1,fun p hp => r.2 p (ProcRecovery.effectBacked u (op.eval u sample) p hp)⟩

end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.SlotModel.StackCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {w : InitialWorld} {i : Fin 16}

copyu_read SlotModel.Borrow.Poll.Scanned.writeEntryKX
copyu_read SlotModel.Borrow.Poll.WriteCall.finishX

theorem Fetch.copyInUC (hw : valid w) {t ret : Addr} {x : View} (st : Stack t)
    (small : (count x).toNat ≤ 32)
    (tree : UserState.Tree x.ram i) (back : UserRun.SlotBacked x.ram i) (present : Present x.ram)
    {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (jrec : ∀ m a v, Direct.UserCopy.Bulk.journal false m i (buffer x) (t-344) (bytes x).toNat a v →
      J a v)
    (ci : C → i ≠ 0)
    (cp : C → ∀ n, n < (bytes x).toNat →
      ¬ Kernel.Spec.PageTable.privatePage.contains (t-344 + bump n))
    (kfree : ∀ p, K p → ¬ KStack p) (klow : ∀ p, K p → p.toNat < 2^32)
    (kq : ∀ n, n < (bytes x).toNat → ¬ K (t-344 + bump n)) :
    ∃ n, ∀ {y : View}, Fetch i t ret x y → Direct.HighCert.Backing x.ram y.ram →
      HighCert.ATrackUC (CopyGuard.Entry i) w C K D J n y
        (Direct.UserCopy.Bulk.Result false i (buffer x) (t-344) (bytes x) (t-424) 0x2086cb y) := by
  obtain ⟨n,run⟩ := UserCopy.Bulk.copyInUX (P := CopyGuard.Entry i) hw x.ram i (buffer x) (bytes x)
  have bb : (bytes x).toNat ≤ 256 := (bytes_bound _ small).2
  have := st.lo
  have := st.hi
  have lt : (344 : Addr) ≤ t := BitVec.le_def.mpr (by change 344 ≤ t.toNat; omega)
  have d : (t-344).toNat = t.toNat - 344 := BitVec.toNat_sub_of_le lt
  refine ⟨n,fun {y} h keep => ?_⟩
  have low := h.low st small tree back present keep
  have hu : Direct.UserCopy.Bulk.user (!false) y = t-344 := by
    simp [Direct.UserCopy.Bulk.user,h.kernel]
  exact (run h.req (fun _ _ => hu ▸ low.buffers D false) (fun _ _ => jrec y.ram) ci cp kfree klow kq
    (fun _ _ => HighCert.OffKey.low hw (by rw [d]; omega))
    (CopyGuard.Entry.poll h.req low h.kernel st.lo st.hi bb)).toC

theorem Scanned.writeUC (hw : valid w) {t ret r : Addr} {x y : View} (h : Scanned i t ret r x y)
    (st : Stack t) (low : ret.toNat < 2^30) (ip : y.pc = 0x20888f) (small : (count x).toNat ≤ 32)
    (data : Direct.UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (back : UserRun.SlotBacked y.ram i) (present : Present y.ram)
    {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (jrec : ∀ m p v, Direct.UserCopy.Bulk.journal true m i (buffer x) (t-344) (bytes x).toNat p v →
      J p v)
    (ci : C → i ≠ 0)
    (cp : C → ∀ n, n < (bytes x).toNat →
      ¬ Kernel.Spec.PageTable.privatePage.contains (t-344 + bump n))
    (kfree : ∀ p, K p → ¬ KStack p) (klow : ∀ p, K p → p.toNat < 2^32)
    (kq : ∀ n, n < (bytes x).toNat → ¬ K (t-344 + bump n)) :
    ∃ cost, HighCert.ATrackUC (CopyGuard.Entry i) w C K D J cost y (Written i t ret r x y) := by
  obtain ⟨n,copy⟩ := UserCopy.Bulk.callerOutC hw x.ram i (buffer x) (bytes x)
  have bb : (bytes x).toNat ≤ 256 := (bytes_bound _ small).2
  have := st.lo
  have := st.hi
  have lt : (344 : Addr) ≤ t := BitVec.le_def.mpr (by change 344 ≤ t.toNat; omega)
  have d : (t-344).toNat = t.toNat - 344 := BitVec.toNat_sub_of_le lt
  refine ⟨5 + ((n+1) + 11),?_⟩
  refine (HighCert.ATrackUC.ofStack (SCertU.pbacked (StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.writeEntryKX h st ip data)) kfree).bind
    fun z ck => ?_
  have buf := st.low (len := bytes x) (bytes_bound _ small).2 (tree.frame ck.1.req.frame)
    (fun a ha => ck.2 a (back a ha)) (fun a ha => ck.2 a (present a ha))
  have hu : Direct.UserCopy.Bulk.user (!true) z = t-344 := by
    simp [Direct.UserCopy.Bulk.user,ck.1.kernel]
  have rdx : z.regs[2] = t-344 := by
    simpa [Direct.UserCopy.Bulk.user] using hu
  have out : RxOutAt z.regs[2] := by
    rw [rdx]
    exact SysTransition.rxOut_low (by rw [d]; omega)
  refine (copy ck.1.req (fun _ _ => hu ▸ buf.buffers (fun _ => False) true) (fun _ _ => jrec z.ram) ci cp kfree
    klow kq (fun _ _ => HighCert.OffKey.low hw (by rw [d]; omega)) out).bind fun u p => ?_
  exact (HighCert.ATrackUC.ofStack (StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.WriteCall.finishX ck.1 st low h.words p) kfree).weaken
    fun _ result => ck.1.returned st h small tree p result.1 result.2

theorem Fetch.copyInUS (hw : valid w) {t ret : Addr} {x : View} (st : Stack t)
    (small : (count x).toNat ≤ 32)
    (tree : UserState.Tree x.ram i) (back : UserRun.SlotBacked x.ram i) (present : Present x.ram)
    {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (jrec : ∀ m a v, Direct.UserCopy.Bulk.journal false m i (buffer x) (t-344) (bytes x).toNat a v →
      J a v)
    (ci : C → i ≠ 0)
    (cp : C → ∀ n, n < (bytes x).toNat →
      ¬ HighCert.ServicePage.contains (t-344 + bump n))
    (kfree : ∀ p, K p → ¬ KStack p) (klow : ∀ p, K p → p.toNat < 2^32)
    (kq : ∀ n, n < (bytes x).toNat → ¬ K (t-344 + bump n)) :
    ∃ n, ∀ {y : View}, Fetch i t ret x y → Direct.HighCert.Backing x.ram y.ram →
      HighCert.ATrackUS (CopyGuard.Entry i) w C K D J n y
        (Direct.UserCopy.Bulk.Result false i (buffer x) (t-344) (bytes x) (t-424) 0x2086cb y) := by
  obtain ⟨n,run⟩ := UserCopy.Bulk.copyInUS (P := CopyGuard.Entry i) hw x.ram i (buffer x) (bytes x)
  have bb : (bytes x).toNat ≤ 256 := (bytes_bound _ small).2
  have := st.lo
  have := st.hi
  have lt : (344 : Addr) ≤ t := BitVec.le_def.mpr (by change 344 ≤ t.toNat; omega)
  have d : (t-344).toNat = t.toNat - 344 := BitVec.toNat_sub_of_le lt
  refine ⟨n,fun {y} h keep => ?_⟩
  have low := h.low st small tree back present keep
  have hu : Direct.UserCopy.Bulk.user (!false) y = t-344 := by
    simp [Direct.UserCopy.Bulk.user,h.kernel]
  exact (run h.req (fun _ _ => hu ▸ low.buffers D false) (fun _ _ => jrec y.ram) ci cp kfree klow kq
    (fun _ _ => HighCert.OffKey.low hw (by rw [d]; omega))
    (CopyGuard.Entry.poll h.req low h.kernel st.lo st.hi bb))

theorem Scanned.writeUS (hw : valid w) {t ret r : Addr} {x y : View} (h : Scanned i t ret r x y)
    (st : Stack t) (low : ret.toNat < 2^30) (ip : y.pc = 0x20888f) (small : (count x).toNat ≤ 32)
    (data : Direct.UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (back : UserRun.SlotBacked y.ram i) (present : Present y.ram)
    {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (jrec : ∀ m p v, Direct.UserCopy.Bulk.journal true m i (buffer x) (t-344) (bytes x).toNat p v →
      J p v)
    (ci : C → i ≠ 0)
    (cp : C → ∀ n, n < (bytes x).toNat →
      ¬ HighCert.ServicePage.contains (t-344 + bump n))
    (kfree : ∀ p, K p → ¬ KStack p) (klow : ∀ p, K p → p.toNat < 2^32)
    (kq : ∀ n, n < (bytes x).toNat → ¬ K (t-344 + bump n)) :
    ∃ cost, HighCert.ATrackUS (CopyGuard.Entry i) w C K D J cost y (Written i t ret r x y) := by
  obtain ⟨n,copy⟩ := UserCopy.Bulk.callerOutS hw x.ram i (buffer x) (bytes x)
  have bb : (bytes x).toNat ≤ 256 := (bytes_bound _ small).2
  have := st.lo
  have := st.hi
  have lt : (344 : Addr) ≤ t := BitVec.le_def.mpr (by change 344 ≤ t.toNat; omega)
  have d : (t-344).toNat = t.toNat - 344 := BitVec.toNat_sub_of_le lt
  refine ⟨5 + ((n+1) + 11),?_⟩
  refine (HighCert.ATrackUS.ofStack (SCertU.pbacked (StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.writeEntryKX h st ip data)) kfree).bind
    fun z ck => ?_
  have buf := st.low (len := bytes x) (bytes_bound _ small).2 (tree.frame ck.1.req.frame)
    (fun a ha => ck.2 a (back a ha)) (fun a ha => ck.2 a (present a ha))
  have hu : Direct.UserCopy.Bulk.user (!true) z = t-344 := by
    simp [Direct.UserCopy.Bulk.user,ck.1.kernel]
  have rdx : z.regs[2] = t-344 := by
    simpa [Direct.UserCopy.Bulk.user] using hu
  have out : RxOutAt z.regs[2] := by
    rw [rdx]
    exact SysTransition.rxOut_low (by rw [d]; omega)
  refine (copy ck.1.req (fun _ _ => hu ▸ buf.buffers (fun _ => False) true) (fun _ _ => jrec z.ram) ci cp kfree
    klow kq (fun _ _ => HighCert.OffKey.low hw (by rw [d]; omega)) out).bind fun u p => ?_
  exact (HighCert.ATrackUS.ofStack (StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.WriteCall.finishX ck.1 st low h.words p) kfree).weaken
    fun _ result => ck.1.returned st h small tree p result.1 result.2

caller_track [
  Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Fetch.copyInX =>
    Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Fetch.copyInUC,
  Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Fetch.copyInX =>
    Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Fetch.copyInUS
] in
  Kernel.Proofs.Direct.SlotModel.Borrow.Poll.AtRetryHandler.pollFrontAllX
  Kernel.Proofs.Direct.SlotModel.Borrow.Poll.freshFrontAllX
  Kernel.Proofs.Direct.SlotModel.Borrow.Poll.AtRetryHandler.pollFrontAllS
  Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.freshFrontAllX

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
