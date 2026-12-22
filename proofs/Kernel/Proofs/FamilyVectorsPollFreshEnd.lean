import Kernel.Proofs.FamilyVectorsPollTypedFacts
import Kernel.Proofs.FamilyVectorsPollPark
import Kernel.Proofs.FamilyVectorsPollSteps
import Kernel.Proofs.RunGuardFreshWide

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.Borrow.Poll (PollExit RetryPollKept Stage pollActual)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c : PlatformState} {l l2 : Nat} {i : Fin 16} {J : Addr → UInt8 → Prop}

theorem body_kept1 {q : Addr} (hq : Inputs q ∧ BodyKeep q ∧ ¬ CallerPrivate i q) :
    RetryPollKept 0x123ff18 i q := by
  have st : SlotModel.Borrow.Poll.Stack 0x123ff18 := ⟨by decide,by decide⟩
  have dn := SlotModel.Borrow.Poll.deadline_nat i
  have hi := i.isLt
  have t0 : (0x123ff18 : Addr).toNat = 0x123ff18 := rfl
  obtain ⟨_,keep,priv⟩ := hq
  have outside : ∀ (h1 : q.toNat < 0x1600000 ∨ (0x1a00000 ≤ q.toNat ∧ q.toNat < 0xa8000000))
      (h2 : ¬ (0x1208fd8 ≤ q.toNat ∧ q.toNat < 0x1209000))
      (h3 : ¬ (0x123fd60 ≤ q.toNat ∧ q.toNat < 0x123ff18)), RetryPollKept 0x123ff18 i q := by
    intro h1 h2 h3
    refine ⟨h1,h2,⟨⟨?_,?_⟩,fun hit => ?_⟩⟩
    · unfold SlotModel.Borrow.Poll.offStack Window; rw [t0]; omega
    · unfold Window; rw [dn]; intro w1; exact priv (by unfold CallerPrivate Window; omega)
    · have := UserCopy.Bulk.slot_high hit
      rcases h1 with h | h <;> omega
  rcases keep with low | drv | boot | top
  · exact outside (.inl (by omega)) (by omega) (by omega)
  · exact outside (.inl (by omega)) (by omega) (by omega)
  · unfold BootPT.area at boot
    exact outside (.inr ⟨boot.1,by omega⟩) (by omega) (by omega)
  · exact outside (.inl (by omega)) (by omega) (by omega)

variable [Kernel.Proofs.NetworkConfig]

theorem freshEnd (hw : valid w) (kc : SlotModel.KernelState h)
    (span : Span e sig (SlotModel.SysTransition.PollTick w e sig b J) l h l2 c)
    (st : Stage w e h (PollExit i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h))) l2 c) :
    EndAtW w e sig b i l h l2 c ∧ Frame (RetryPollKept 0x123ff18 i) h.cpu.external c.cpu.external := by
  have stack : SlotModel.Borrow.Poll.Stack 0x123ff18 := ⟨by decide,by decide⟩
  obtain ⟨d,thr,mx1,res,_,kc2,mx2⟩ := st
  have full := SlotModel.Borrow.Poll.Through.result thr res
  have kst := SlotModel.SysTransition.KernelState.ofTrapResult kc full kc2
  obtain ⟨ready,_,kept,data,_,backing,y,⟨z,done,sh⟩,rel,stable⟩ := full
  have fr := pollActual hw done sh stable
  obtain ⟨_,rt,_⟩ := done
  refine ⟨⟨span.map fun _ _ _ _ _ hit => .inl (.inr (.inr hit.1)),ready.toReady,kst,kept,data,backing,
    SlotModel.SysTransition.PollTick.tables span,
    fun old => SlotModel.SysTransition.PollTick.memory span kept old,
    fun p => SlotModel.SysTransition.PollTick.priorBlock span p,
    fun v => mx2 (mx1 v),?_,?_,?_,?_,fr.mono fun _ hq => body_kept1 hq,
    fun old => old.fields (fr.mono fun _ hp => SlotModel.Borrow.Poll.retryPollKept_tables stack hp)
      (fun q _ _ hp => backing q hp)⟩,fr⟩
  · exact rel.pc.trans (sh.pc.trans rt.pc)
  · rw [rel.regs,sh.regs,rt.sp]; rfl
  · rw [rel.regs,sh.regs]; exact rt.bx
  · rw [rel.regs,sh.regs]; exact rt.r15

end Kernel.Proofs.Direct.RunGuardCold.Fresh
