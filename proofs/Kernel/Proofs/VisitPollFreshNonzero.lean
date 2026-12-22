import Kernel.Proofs.VisitPollFreshTrack
import Kernel.Proofs.FamilyVectorsPollRetrySlot
import Kernel.Proofs.NicAdminMacCopySEntry
import Kernel.Proofs.NicAdminMacCopySRead

variable [Kernel.Proofs.NetworkConfig]

tames_read SlotModel.Borrow.Poll.freshFrontAllX

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (WideKeep PollTickS segmentTypedSAtK)
open SlotModel.Borrow.Poll (Stage FrontEnd PollExit pollJ Stack count bytes bytes_bound
  tx_stack service_array widen_array chainNonzeroS)
open Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll
  (freshFrontAllX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {l : Nat} {h : PlatformState}

theorem startStage {Q : View → Prop} {n : Nat}
    (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (s : HandlerStart w e i h)
    (cert : SlotModel.HighCert.ATrackS w True WideKeep (fun _ => False) (pollJ i) n
      (Direct.HighCert.mask w (view h)) Q) :
    Resume.PlanCost e sig (PollTickS w e sig base (pollJ i)) n l h (Stage w e h Q) := by
  have plan := segmentTypedSAtK (sig := sig) (k := l) base he hw (.refl _) (.refl _)
    cert (pollJ.protects hw _) s.ready (.inl s.kernel.segments) s.avail
    (pollJ.dma _) (pollJ.nic hw _) s.kernel.cs
  refine plan.weaken ?_
  rintro t d ⟨⟨span,_,⟨⟨_,res⟩,kc⟩⟩,avail⟩
  exact ⟨h,⟨s.ready,.inl s.kernel.segments,.refl _,.refl _,.refl _,fun _ hp => hp,s.avail⟩,
    id,res,avail,kc,SlotModel.Trap.MxKeeps.along span
      (fun hit => (SlotModel.SysTransition.CodeCheck.check hit).1.1.1.2)⟩

theorem nonzeroBody (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (s : HandlerStart w e i h) (ne : i ≠ 0) :
    ∃ m, Resume.PlanCost e sig (PollTickS w e sig base (pollJ i)) m l h
      (Stage w e h (PollExit i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h)))) := by
  by_cases big : 32 < (count (Direct.HighCert.mask w (view h))).toNat
  · exact ⟨4,startStage base he hw s (invalid hw s big)⟩
  have small := Nat.le_of_not_gt big
  have stack : Stack 0x123ff18 := ⟨by decide,by decide⟩
  have pam := SlotModel.Borrow.Poll.PollAt.masked hw s.args
  obtain ⟨data,tree,present,nz⟩ := maskedInputs hw s
  have backing := Direct.HighCert.mask_backed (x := view h) hw s.slots
  have bb : (bytes (Direct.HighCert.mask w (view h))).toNat ≤ 256 := (bytes_bound _ small).2
  obtain ⟨m,cert⟩ := freshFrontAllX hw stack pam.pc pam.top pam.proc pam.buf pam.cnt pam.tim pam.word
    (by decide) small data tree backing present nz (C := True) (D := fun _ => False)
    (J := pollJ i) (fun _ _ _ log => tx_stack stack bb log) (fun _ => ne)
    (fun _ k hk => service_array stack (by omega)) (fun k hk => widen_array stack (by omega))
  have first : Resume.PlanCost e sig (PollTickS w e sig base (pollJ i)) m l h
      (Stage w e h (FrontEnd i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h)))) :=
    startStage base he hw s cert
  obtain ⟨_,path⟩ := RunGuardCold.Cost.bindVariable first fun st =>
    chainNonzeroS base he hw stack (by decide) ne small nz data tree s.tables.files
      s.tables.balanced s.tables.ends s.slots st
  exact ⟨_,path⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
