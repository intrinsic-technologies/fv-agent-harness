import Kernel.Proofs.HighCertMasked
import Kernel.Proofs.UserCopyRunLowPolicy
import Kernel.Proofs.UserFaultCheckedSwitchDispatch

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtRetryHandler procWord saved GuardBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {i : Fin 16} {sp : Addr} {xs v : View}

theorem low_unmasked (hw : valid w) {p : Addr} (lo : p.toNat < 2^32) : ¬ w.inPayload 3 p := by
  rw [payload_iff hw]
  omega

theorem input_unmasked (hw : valid w) {p : Addr} (hp : Direct.Inputs p) : ¬ w.inPayload 3 p :=
  outside_payload hw 3 p (.inr (.inr hp))

theorem AtRetryHandler.masked (hw : valid w) (st : sp = 0x123fec8 ∨ sp = 0x123fea8)
    (h : AtRetryHandler i sp xs v) : AtRetryHandler i sp xs (Direct.HighCert.mask w v) := by
  have mf := Direct.HighCert.mask_frame w v
  have ret : memLoad (Direct.HighCert.mask w v).ram sp 64 = 0x20858a := by
    rw [← h.ret]
    refine mf.load (n := 64) ⟨?_,?_,fun p _ hp => low_unmasked hw (by
      rcases st with rfl | rfl <;> simp only [BitVec.reduceToNat] at hp <;> omega)⟩ <;>
      rcases st with rfl | rfl <;> decide
  refine ⟨h.pc,h.proc,h.first,h.second,h.third,h.spAt,ret,h.keep,?_,?_⟩
  · refine h.stack.trans (mf.mono fun p hp => low_unmasked hw ?_)
    unfold SysTransition.RetryStack at hp
    omega
  · exact h.guards.trans (mf.mono fun p hp => input_unmasked hw (GuardBytes.input hp))

def pollJ (i : Fin 16) : Addr → UInt8 → Prop := fun a v => Workspace a ∨ UserCopy.Bulk.slotStores true i a v

theorem pollJ.protects (hw : valid w) (i : Fin 16) : Direct.HighCert.Protects w (pollJ i) :=
  UserCopy.Bulk.Low.protects hw (UserCopy.Bulk.slotStores.protects hw true i)

open Kernel.Proofs.Direct.Schedule (procTF procTF_nat cell) in
theorem handler_words {x a : View} (h : AtRetryHandler i sp x a)
    (st : sp = 0x123fec8 ∨ sp = 0x123fea8)
    (away : Frame (SlotModel.FaultDispatch.RetryAway sp) x.ram a.ram) :
    ∀ j, j < 22 → saved a (512+8*j) = procWord i x.ram j := by
  intro j hj
  have ins := SysTransition.savedInside i j hj
  have c : (cell (procTF i) j).toNat = (procTF i).toNat + 8*j :=
    addr_sum _ _ (by rw [procTF_nat]; have := i.isLt; omega)
  have addr : Schedule.procAddr i + bump (512+8*j) = cell (procTF i) j := by
    rw [← bump_add,← BitVec.add_assoc]
    rfl
  unfold saved
  rw [h.proc,addr]
  refine away.load (n := 64) ⟨ins.1,ins.2.1,fun p lo hi => ⟨ins.2.2 p lo hi,?_⟩⟩
  have := i.isLt
  rw [c,procTF_nat] at lo hi
  unfold Window
  rcases st with rfl | rfl <;> simp only [BitVec.reduceSub,BitVec.reduceToNat] <;> omega

theorem masked_words (hw : valid w) {x a : View}
    (words : ∀ j, j < 22 → saved a (512+8*j) = procWord i x.ram j) (proc : a.regs[7] = Schedule.procAddr i) :
    ∀ j, j < 22 → saved (Direct.HighCert.mask w a) (512+8*j) = procWord i x.ram j := by
  intro j hj
  rw [← words j hj]
  unfold saved
  change memLoad (Direct.HighCert.mask w a).ram (a.regs[7] + bump (512+8*j)) 64 = _
  rw [proc]
  have b : (Schedule.procAddr i + bump (512+8*j)).toNat = 0x20d210 + 912*i.val + (512+8*j) :=
    ProcessRun.field_nat i (by omega)
  refine (Direct.HighCert.mask_frame w a).load (n := 64) ⟨by have := i.isLt; omega,
    by have := i.isLt; omega,fun p _ hp => low_unmasked hw (by have := i.isLt; omega)⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
