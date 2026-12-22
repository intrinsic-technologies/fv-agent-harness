import Kernel.Proofs.FamilyVectorsPollTracksSlot
import Kernel.Proofs.FamilyVectorsPollTracksRxCheck
import Kernel.Proofs.SlotCopyOutEntry
import Kernel.Proofs.SysTransitionCopyOutEntry

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.SlotModel.StackCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {i : Fin 16}

theorem Scanned.writeExactWithRxCheck (hw : valid w) {t ret r : Addr} {x y : View} (h : Scanned i t ret r x y)
    (st : Stack t) (low : ret.toNat < 2^30) (ip : y.pc = 0x20888f) (small : (count x).toNat ≤ 32)
    (data : Direct.UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (back : UserRun.SlotBacked y.ram i) (present : Present y.ram)
    {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (jrec : ∀ m, Frame (SlotInit.pages i) x.ram m → ∀ p v,
      Direct.UserCopy.Bulk.journal true m i (buffer x) (t-344) (bytes x).toNat p v →
      J p v)
    (ci : C → i ≠ 0)
    (cp : C → ∀ n, n < (bytes x).toNat →
      ¬ Kernel.Spec.PageTable.privatePage.contains (t-344 + bump n))
    (kfree : ∀ p, K p → ¬ KStack p) (klow : ∀ p, K p → p.toNat < 2^32)
    (kq : ∀ n, n < (bytes x).toNat → ¬ K (t-344 + bump n)) :
    ∃ cost, HighCert.ATrackC w C K D J cost y (Written i t ret r x y) := by
  obtain ⟨n,copy⟩ := UserCopy.Bulk.copyOutEntry hw x.ram i (buffer x) (bytes x)
  have bb : (bytes x).toNat ≤ 256 := (bytes_bound _ small).2
  have := st.lo
  have := st.hi
  have lt : (344 : Addr) ≤ t := BitVec.le_def.mpr (by change 344 ≤ t.toNat; omega)
  have d : (t-344).toNat = t.toNat - 344 := BitVec.toNat_sub_of_le lt
  refine ⟨5 + ((n+1) + 11),?_⟩
  refine (HighCert.ATrackC.ofStack (SCertX.pbacked (h.writeEntryKX st ip data)) kfree).bind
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
  refine (copy ck.1.req (fun _ _ => hu ▸ buf.buffers D true) (fun _ _ => jrec z.ram ck.1.req.frame) ci cp kfree
    klow kq (fun _ _ => HighCert.OffKey.low hw (by rw [d]; omega)) out).bind fun u p => ?_
  exact (HighCert.ATrackC.ofStack (WriteCall.finishX ck.1 st low h.words p) kfree).weaken
    fun _ result => ck.1.returned st h small tree p result.1 result.2

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll

namespace Kernel.Proofs.Direct.SlotModel.HighCert
set_option maxHeartbeats 3000000
tames_read SlotModel.Borrow.Poll.Scanned.writeExactWithRxCheck
end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll

theorem Scanned.writeExactForCallerSlot :
    type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.writeExactWithRxCheck :=
  @Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.writeExactWithRxCheck

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
