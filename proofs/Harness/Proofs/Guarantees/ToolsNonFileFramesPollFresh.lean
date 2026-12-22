import Harness.Proofs.Guarantees.ToolsNonFileFramesPollAttempt
import Harness.Proofs.Guarantees.ToolsNonFileFramesPollZero
import Harness.Proofs.Guarantees.ToolsNonFileFramesPollSlot
import Kernel.Proofs.VisitPollFreshNonzero

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (WideKeep PollTickX PollTickS widen_kfree)
open SlotModel.Borrow.Poll (Stage FrontEnd PollExit pollJ Stack count bytes bytes_bound
  tx_stack service_array widen_array chainExactSlot chainExactZero StageExact invalidExact)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {l : Nat} {h : PlatformState}

theorem bodyExact (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (s : HandlerStart w e i h) :
    ∃ m, Resume.PlanCost e sig (PollTickX w e sig base (pollJ i)) m l h
      (StageExact w e h i 0x123ff18 0x200cae) := by
  have stack : Stack 0x123ff18 := ⟨by decide,by decide⟩
  have pam := SlotModel.Borrow.Poll.PollAt.masked hw s.args
  by_cases big : 32 < (count (Direct.HighCert.mask w (view h))).toNat
  · have cert : SlotModel.HighCert.ATrackS w True WideKeep (fun _ => False) (pollJ i) 4
        (Direct.HighCert.mask w (view h))
        (fun z => PollExit i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h)) z ∧
          z.ram = (Direct.HighCert.mask w (view h)).ram) :=
      (SlotModel.HighCert.ATrackS.ofStack
        (SlotModel.Borrow.Poll.invalidAtX stack pam.pc pam.top pam.cnt pam.word (by decide) big)
        (fun _ hp => widen_kfree hp)).weaken fun _ q =>
          ⟨SlotModel.Borrow.Poll.invalidExitAt q,q.2.2.2.2⟩
    have path := startStage (sig := sig) (l := l) base he hw s cert
    exact ⟨4,(path.map fun _ _ _ _ _ tick => tick.drop).weaken fun st => invalidExact hw st⟩
  have small := Nat.le_of_not_gt big
  obtain ⟨data,tree,present,nz⟩ := maskedInputs hw s
  have backing := Direct.HighCert.mask_backed (x := view h) hw s.slots
  have bb : (bytes (Direct.HighCert.mask w (view h))).toNat ≤ 256 := (bytes_bound _ small).2
  by_cases ne : i = 0
  · subst i
    have root : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0 :=
      fun _ act => Option.some.inj (act.symm.trans s.root)
    obtain ⟨m,cert⟩ := SlotModel.Borrow.Poll.freshFrontAllX hw stack pam.pc pam.top pam.proc
      pam.buf pam.cnt pam.tim pam.word (by decide) small data tree backing present nz
      (C := False) (D := fun _ => False) (J := pollJ 0)
      (fun _ _ _ log => tx_stack stack bb log) (fun f => f.elim)
      (fun f => f.elim) (fun k hk => widen_array stack (by omega))
    have plan := SlotModel.SysTransition.segmentTypedXAtK0 (sig := sig) (k := l) base he hw
      (.refl _) (.refl _) cert (pollJ.protects hw _) s.ready (.inl s.kernel.segments)
      s.avail root (pollJ.dma _) (pollJ.nic hw _) s.kernel.cs
    have first : Resume.PlanCost e sig (PollTickX w e sig base (pollJ 0)) m l h
        (Stage w e h (FrontEnd 0 0x123ff18 0x200cae (Direct.HighCert.mask w (view h)))) := by
      refine plan.weaken ?_
      rintro t d ⟨⟨span,_,⟨⟨_,res⟩,kc⟩⟩,avail,_⟩
      exact ⟨h,⟨s.ready,.inl s.kernel.segments,.refl _,.refl _,.refl _,fun _ hp => hp,s.avail⟩,
        id,res,avail,kc,SlotModel.Trap.MxKeeps.along span
          (fun hit => (SlotModel.SysTransition.CodeCheck.check hit).1.2)⟩
    obtain ⟨_,path⟩ := RunGuardCold.Cost.bindVariable
        (S := StageExact w e h 0 0x123ff18 0x200cae) first fun st => by
      obtain ⟨_,tail⟩ := chainExactZero (sig := sig) base he hw stack (by decide) small nz
        data tree s.tables.files s.tables.balanced s.tables.ends s.slots root st
      exact ⟨_,tail.map fun _ _ _ _ _ hit => hit.drop⟩
    exact ⟨_,path⟩
  obtain ⟨m,cert⟩ :=
    SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.freshFrontAllX
      hw stack pam.pc pam.top pam.proc pam.buf pam.cnt pam.tim pam.word
      (by decide) small data tree backing present nz (C := True) (D := fun _ => False)
      (J := pollJ i) (fun _ _ _ log => tx_stack stack bb log) (fun _ => ne)
      (fun _ k hk => service_array stack (by omega)) (fun k hk => widen_array stack (by omega))
  have first : Resume.PlanCost e sig (PollTickS w e sig base (pollJ i)) m l h
      (Stage w e h (FrontEnd i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h)))) :=
    startStage base he hw s cert
  obtain ⟨_,path⟩ := RunGuardCold.Cost.bindVariable first fun st =>
    chainExactSlot base he hw stack (by decide) ne small nz data tree s.tables.files
      s.tables.balanced s.tables.ends s.slots st
  exact ⟨_,path.map fun _ _ _ _ _ hit => hit.drop⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
