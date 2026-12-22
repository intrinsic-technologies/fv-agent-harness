import Kernel.Proofs.BorrowFormsPollStack
import Kernel.Proofs.UserCopyRunSlotUAccess
import Kernel.Proofs.UserStateTree

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {t ret : Addr} {x y z : View} {m n : Ram}

def offStack (t p : Addr) : Prop := ¬ Window (t.toNat-440) 440 p

theorem Stack.layout (st : Stack t) (fr : Frame (offStack t) m n)
    (data : Direct.UserMap.LayoutWords m) : Direct.UserMap.LayoutWords n := by
  apply data.frame
  apply fr.mono
  intro p hp
  have := st.lo
  unfold Direct.UserMap.layoutArea Window at hp
  unfold offStack Window
  omega

theorem Stack.pages (st : Stack t) (fr : Frame (offStack t) m n) :
    Frame (SlotInit.pages i) m n := by
  apply fr.mono
  intro p hp
  have area := UserState.pages_area i p hp
  have := st.hi
  have := st.lo
  unfold BootPT.area at area
  unfold offStack Window
  omega

theorem Stack.shift48 (st : Stack t) : (t-48).toNat = t.toNat-48 :=
  st.down 48 (by decide)

theorem Stack.shift352 (st : Stack t) : (t-352).toNat = t.toNat-352 :=
  st.down 352 (by decide)

theorem Stack.shift424 (st : Stack t) : (t-424).toNat = t.toNat-424 :=
  st.down 424 (by decide)

theorem Stack.shift440 (st : Stack t) : (t-424-16).toNat = t.toNat-440 := by
  have v : t-424-16 = t-440 := by simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [v]
  exact st.down 440 (by decide)

theorem Stack.callee (st : Stack t) : Inside Workspace (t-352) 8 :=
  st.inside 352 8 (by decide) (by decide)

theorem Stack.bulk (st : Stack t) : Inside Workspace (t-424) 80 :=
  st.inside 424 80 (by decide) (by decide)

theorem Stack.call_words (st : Stack t) (w : Direct.UserCopy.Words (t-48) ret x m) (target : Addr) :
    Direct.UserCopy.Words (t-48) ret x (memStore m (t-352) target) := by
  apply UserCopy.Words.frame w st.saves
  have := st.shift352
  have := st.shift48
  have := st.hi
  have := st.lo
  apply Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
  intro p hp
  unfold Window at hp
  omega

theorem Stack.call_frame (st : Stack t) (fr : Frame (offStack t) m n) (target : Addr) :
    Frame (offStack t) m (memStore n (t-352) target) := by
  have := st.shift352
  have := st.hi
  have := st.lo
  apply Frame.afterWrite _ _ _ fr (by omega)
  intro p hp
  unfold offStack Window at hp
  omega

theorem Stack.save_frame (st : Stack t) (x : View) :
    Frame (offStack t) x.ram (Direct.UserCopy.saved (t-48) x) := by
  apply (UserCopy.saved_frame st.saves x).mono
  intro p hp
  have := st.shift48
  have := st.lo
  unfold offStack Window at hp
  unfold Window
  omega

theorem bytes_bound (v : Addr) (small : v.toNat ≤ 32) :
    (v <<< 3).toNat = 8 * v.toNat ∧ (v <<< 3).toNat ≤ 256 := by
  simp only [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

structure ReadCall (t : Addr) (x y : View) : Prop where
  bulk : UserCopy.Bulk.Caller false (t-424) 0x2086cb y
  di : y.regs[7] = x.regs[7]
  si : y.regs[6] = t-344
  dx : y.regs[2] = x.regs[6]
  cx : y.regs[1] = x.regs[2] <<< 3
  bx : y.regs[3] = x.regs[6]
  bp : y.regs[5] = t-8
  r12 : y.regs[12] = x.regs[1]
  r13 : y.regs[13] = x.regs[2]
  r14 : y.regs[14] = x.regs[7]
  r15 : y.regs[15] = x.regs[2] <<< 3
  ram : y.ram = memStore (Direct.UserCopy.saved (t-48) x) (t-352) (0x2086cb#64)

theorem ReadCall.frame (h : ReadCall t x y) (st : Stack t) : Frame (offStack t) x.ram y.ram := by
  rw [h.ram]
  exact st.call_frame (st.save_frame x) _

theorem ReadCall.words (h : ReadCall t x y) (st : Stack t) (word : memLoad x.ram t 64 = ret) :
    Direct.UserCopy.Words (t-48) ret x y.ram := by
  rw [h.ram]
  exact st.call_words (saved_words st word) _

theorem ReadCall.request (h : ReadCall t x y) (st : Stack t)
    (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (data : Direct.UserMap.LayoutWords m) (fr : Frame (offStack t) m x.ram) :
    UserCopy.Bulk.Request m false i x.regs[6] (x.regs[2] <<< 3) (t-424) 0x2086cb y := by
  have f := fr.trans (h.frame st)
  have := st.shift424
  have := st.lo
  have := st.hi
  exact ⟨h.bulk,h.di.trans proc,h.dx,h.cx,st.layout f data,st.pages f,by omega,by omega⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
