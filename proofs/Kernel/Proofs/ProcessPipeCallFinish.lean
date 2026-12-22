import Kernel.Proofs.ProcessPipeCallPrepared

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysRead hiding return_value success
open Kernel.Proofs.Direct.SlotModel.SysTransition (phys_kstack)
open Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead
  (return_value success)
open Kernel.Proofs.Direct.PrepCopy.Pipe (headAddr countAddr consumeRam)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

variable {w : InitialWorld} {C : Prop} {i p : Fin 16} {j : Fin 128}
  {s ret : Addr} {x z y : View}

theorem finishTrack (h : Caller s ret x) (st : Stack s) (ready : Prepared i p s ret x z)
    (keep : ∀ q, (peek x.ram q).isSome → (peek z.ram q).isSome)
    (used : Used i x j) (kind : tag x.ram j = 3) (obj : (object x.ram j).toNat = p.val)
    (pos : 0 < amount x p) (consumed : PrepCopy.Pipe.ConsumePost p (amount x p) z y) :
    Track w C x.ram i x.regs[2] (amount x p) 10 y (fun u =>
      Post i s ret x u ∧ Piped i p s ret (amount x p) x u ∧ ReadBytes i p x (amount x p) u.ram) := by
  have saved : Direct.UserCopy.Words (s+8) ret x y.ram := by
    refine SlotModel.UserCopy.Words.frame ready.words h.upper (consumed.frame.mono ?_)
    intro q hq
    have lo := st.lo
    have addr := st.words_nat
    have fromPipe := PrepCopy.Pipe.head_nat p
    unfold Window at hq ⊢
    omega
  have tail := return_value h ((consumed.regs 4 (by decide) (by decide)).trans ready.sp)
    saved (success consumed.pc)
  refine (HighCert.ATrackC.ofStack tail phys_kstack).weaken ?_
  rintro u ⟨back,mem⟩
  rw [consumed.regs 3 (by decide) (by decide),ready.len] at back
  have ram := mem.trans consumed.ram
  have ha := PrepCopy.Pipe.head_nat p
  have ca := PrepCopy.Pipe.count_nat p
  have head : PrepCopy.Pipe.head z.ram p = PrepCopy.Pipe.head x.ram p :=
    ready.frame.load (a := headAddr p) (n := 32)
      ⟨by omega,by omega,fun _ _ _ => st.low i (by omega)⟩
  have cnt : PrepCopy.Pipe.count z.ram p = PrepCopy.Pipe.count x.ram p :=
    ready.frame.load (a := countAddr p) (n := 32)
      ⟨by omega,by omega,fun _ _ _ => st.low i (by omega)⟩
  have frame : Frame (fun q => ¬ Window (headAddr p).toNat 8 q) z.ram u.ram := by
    rw [mem]
    exact consumed.frame
  have piped : Piped i p s ret (amount x p) x u := by
    refine ⟨back,(ready.frame.mono fun _ h => h.1).trans (frame.mono fun _ h => h.2),?_,?_⟩
    · rw [PrepCopy.Pipe.head,ram,consumeRam,read_past _ _ _ _ _ (by unfold Separate; omega),
        read_back _ _ _ (by decide) (by decide),PrepCopy.Pipe.newHead,head]
      rfl
    rw [PrepCopy.Pipe.count,ram,consumeRam,read_back _ _ _ (by decide) (by decide),cnt]
  refine ⟨⟨back.at_result,.pipe used kind obj pos piped,?_⟩,piped,readFrame ready.bytes (frame.mono ?_)⟩
  · rw [mem]
    exact fun q hq => consumed.present q (keep q hq)
  intro q hq
  have := Direct.UserCopy.Bulk.slot_high hq
  unfold Window
  omega

end Kernel.Proofs.Direct.ProcessPipeCall
