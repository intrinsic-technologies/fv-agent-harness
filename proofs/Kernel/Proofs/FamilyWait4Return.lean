import Kernel.Proofs.SysTransitionRetryResult
import Kernel.Proofs.FamilyWait4HandlerReturns

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.FamilyWait4 (Stack pushRam freeRam Below FreeWin)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (RetryReturn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {a c : PlatformState} {x y z : View}
  {S : Addr} {i : Fin 16} {P : Addr → Prop}

def WaitKeep (S : Addr) (i : Fin 16) (p : Addr) : Prop :=
  Inputs p ∧ ¬ Below S p ∧ ¬ (c6iMetalLayout.slotRange i).contains p ∧ ∀ k, k < 16 → ¬ FreeWin k p

theorem shadowFrame (hw : valid w) (hP : ∀ p, P p → Inputs p)
    (sh : Direct.HighCert.Shadow w z y) (fz : Frame P (Direct.HighCert.mask w x).ram z.ram) :
    Frame P x.ram y.ram := fun p hp => by
  have np := Direct.outside_payload hw 3 p (.inr (.inr (hP p hp)))
  exact (sh.mem p np).trans ((fz p hp).trans
    ((Direct.HighCert.Shadow.masked w x).mem p np).symm)

theorem WaitDone.keep (stack : Stack S) (done : WaitDone S x i z) :
    Frame (WaitKeep S i) x.ram z.ram := by
  rcases done with ⟨_,r⟩ | ⟨k,m,hk,_,r,fm,_⟩ | ⟨m,r,fm⟩
  · rw [r.ram]
    exact (Direct.FamilyWait4.push_frame stack x).mono fun _ h => h.2.1
  · rw [r.ram]
    exact (fm.mono fun _ h => ⟨h.2.1,h.2.2.1⟩).trans
      ((Direct.FamilyWait4.free_frame hk m).mono fun _ h => h.2.2.2 k hk)
  · rw [r.ram]
    exact fm.mono fun _ h => h.2.1

theorem WaitDone.returned (done : WaitDone S x i z) :
    ∃ r m, Direct.FamilyWait4.Returned S x r m z := by
  rcases done with ⟨_,r⟩ | ⟨_,_,_,_,r,_⟩ | ⟨_,r,_⟩
  · exact ⟨_,_,r⟩
  · exact ⟨_,_,r⟩
  · exact ⟨_,_,r⟩

theorem keep_retryStack (st : S = 0x123fec8 ∨ S = 0x123fea8) {p : Addr} (hp : RetryStack S p) :
    WaitKeep S i p := by
  refine ⟨RetryStack.input st hp,?_,fun hit => ?_,fun k hk hw => ?_⟩
  · unfold Below; unfold RetryStack at hp; omega
  · have := UserCopy.Bulk.slot_high hit
    unfold RetryStack at hp
    omega
  · unfold FreeWin at hw
    rw [Direct.FamilyWait4.slot_toNat hk] at hw
    unfold RetryStack at hp
    rcases st with rfl | rfl <;> simp only [BitVec.reduceToNat] at hp <;> omega

def RestoreWords (p : Addr) : Prop :=
  Inputs p ∧ p.toNat < 0x211d60 ∧ ∀ k, k < 16 → ¬ FreeWin k p

theorem restore_keep (st : S = 0x123fec8 ∨ S = 0x123fea8) {p : Addr} (hp : RestoreWords p) :
    WaitKeep S i p := by
  have lowp := hp.2.1
  refine ⟨hp.1,?_,fun hit => ?_,hp.2.2⟩
  · unfold Below
    rcases st with rfl | rfl <;> simp only [BitVec.reduceToNat] <;> omega
  · have := UserCopy.Bulk.slot_high hit
    have := hp.2.1
    omega

theorem waitReturning (hw : valid w) (st : S = 0x123fec8 ∨ S = 0x123fea8)
    (ret : memLoad (Direct.HighCert.mask w x).ram S 64 = 0x20858a)
    (cur : Inside RestoreWords 0x20d1f0 4) (word : ∀ u, Inside RestoreWords (rootAddr u) 8)
    (done : WaitDone S (Direct.HighCert.mask w x) i z) (sh : Direct.HighCert.Shadow w z y) :
    Returning S RestoreWords x y := by
  have fz := WaitDone.keep (.inr st) done
  have fy : Frame (WaitKeep S i) x.ram y.ram := shadowFrame hw (fun _ h => h.1) sh fz
  obtain ⟨r,m,rt⟩ := done.returned
  refine ⟨sh.pc.trans (rt.pc.trans ret),by rw [sh.regs]; exact rt.sp,?_,
    fy.mono fun _ hp => keep_retryStack st hp,fy.mono fun _ hp => restore_keep st hp,cur,word⟩
  intro j hj mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rw [sh.regs]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rt.bx
  · exact rt.bp
  · exact rt.r12
  · exact rt.r13
  · exact rt.r14
  · exact rt.r15

end Kernel.Proofs.Direct.SlotModel.SysTransition
