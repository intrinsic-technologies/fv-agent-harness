import Harness.Proofs.Guarantees.ToolsNonFileFramesPollTarget
import Harness.Proofs.Guarantees.ToolsNonFileFramesPollWrite
import Kernel.Proofs.FamilyVectorsPollFreshRxCheck
import Harness.Proofs.FamilyChoice

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep WideKeep widen_kfree widen_klow)
open Kernel.Proofs.Direct.SlotModel.SysTransition (PollServiceKeep pollServiceKeep_kfree pollServiceKeep_klow)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a c h : PlatformState}
  {t ret : Addr} {i : Fin 16} {l : Nat}

theorem chainExactZero (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (stack : Stack t) (low : ret.toNat < 2^30)
    (small : (count (Direct.HighCert.mask w (view a))).toNat ≤ 32)
    (nzm : Direct.NanoTime.mhz (Direct.HighCert.mask w (view a)).ram ≠ 0)
    (data : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view a)).ram)
    (tree : UserState.Tree (Direct.HighCert.mask w (view a)).ram 0)
    (files : KernelObjects.FdPipe.FdTables a.cpu.external) (bal : FsRun.Balanced a.cpu.external)
    (ends : FsRun.Ends a.cpu.external) (slots : UserRun.SlotBacked a.cpu.external 0)
    (root : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some v → v = 0)
    (st0 : Stage w e a (FrontEnd 0 t ret (Direct.HighCert.mask w (view a))) l c) :
    ∃ n, Resume.PlanCost e sig (SysTransition.PollTickXZ w e sig base (pollJ 0)) n l c
      (StageExact w e a 0 t ret) := by
  have mf := Direct.HighCert.mask_frame w (view a)
  have safe := pollJ.protects hw 0
  have dma := pollJ.dma 0
  have nic := pollJ.nic hw 0
  have bb : (bytes (Direct.HighCert.mask w (view a))).toNat ≤ 256 := (bytes_bound _ small).2
  have fr0 : Frame (LowKeep 0) a.cpu.external (Direct.HighCert.mask w (view a)).ram :=
    mf.mono fun q hq => low_unmasked hw (by have := hq.1; omega)
  have scan : ∃ n, Resume.PlanCost e sig (SysTransition.PollTickXZ w e sig base (pollJ 0)) n l c
      (Stage w e a (ScanExact 0 t ret (Direct.HighCert.mask w (view a)))) := by
    by_cases zc : count (Direct.HighCert.mask w (view a)) = 0
    · refine ⟨0,.here (Stage.mono st0 fun z q => ?_)⟩
      rcases q with s | f
      · exact Or.inl ⟨0,AtScan.empty s zc⟩
      · exact Or.inr f
    by_cases off : canNet (Direct.HighCert.mask w (view a)).ram = 0
    · exact Stage.nextXZ (sig := sig) (S := ScanExact 0 t ret (Direct.HighCert.mask w (view a)))
        base he hw st0 safe dma nic fun z _ q _ _ _ => by
        rcases q with s | f
        · have fr : Frame (LowKeep 0) a.cpu.external z.ram :=
            fr0.trans (s.frame.mono fun _ hq => low_poll stack hq)
          have dz : (0 : Fin 16) = 0 → canNet z.ram = 0 := fun _ =>
            (s.frame.load (n := 32) (canNet_inside stack)).trans off
          obtain ⟨m,ct⟩ := scanCertDXZ s stack zc small dz files bal ends fr
          exact ⟨m,ct.weaken fun _ q => Or.inl ⟨_,q.1.1,q.1.2.1⟩⟩
        · exact ⟨0,.done (Or.inr f)⟩
    · refine Stage.casesXZ (base := base)
        (T1 := fun z => AtScan 0 t ret (Direct.HighCert.mask w (view a)) z)
        (T2 := fun z => ReadFault t ret (Direct.HighCert.mask w (view a)) z)
        st0 (fun z q => q) (fun s => ?_) (fun s => ⟨0,.here (Stage.mono s fun z f =>
          Or.inr f)⟩)
      have s0 : Stage w e a (LoopAt t ret (Direct.HighCert.mask w (view a)) 0) _ _ :=
        Stage.mono s fun z q => ⟨z,q,zc,LoopN.start q zc⟩
      exact servicePollScanExact (sig := sig) base he hw stack small off files bal ends fr0 _ 0 _ _ rfl
        (Nat.zero_le _) s0
  obtain ⟨m2,p2⟩ := scan
  obtain ⟨m3,p3⟩ := RunGuardCold.Cost.bindVariable p2 fun st =>
    Stage.nextXZ (S := WaitExact 0 t ret (Direct.HighCert.mask w (view a)))
      base he hw st safe dma nic fun z _ q _ _ _ => by
      rcases q with ⟨r,pc,sc⟩ | ex
      · exact ⟨_,(HighCert.ATrackC.ofStack (Scanned.waitKX sc stack pc nzm)
          (fun _ hp => pollServiceKeep_kfree hp)).weaken fun _ q => Or.inl ⟨r,z,q⟩⟩
      · exact ⟨0,.done (Or.inr ex)⟩
  obtain ⟨_,plan⟩ := RunGuardCold.Cost.bindVariable (S := StageExact w e a 0 t ret) p3 fun st => by
    have before := beforeWrite hw stack st
    let J := pollTarget 0 (Direct.HighCert.mask w (view a))
    have safeJ : Direct.HighCert.Protects w J := fun p v h => safe p v (targetSlot _ _ h)
    have dmaJ : ∀ p v, J p v → ¬ Direct.HighCert.Dma p := fun p v h => dma p v (targetSlot _ _ h)
    have nicJ : ∀ p v, J p v → ¬ NicMemory pin w p := fun p v h => nic p v (targetSlot _ _ h)
    obtain ⟨m4,p4⟩ :=
      Stage.next0XZ (sig := sig) (S := PollExit 0 t ret (Direct.HighCert.mask w (view a)))
        base he hw st root safeJ dmaJ nicJ fun z y q sh same thr => by
        rcases q with ⟨r,y0,wt⟩ | ex
        · have sc := wt.toScanned
          obtain ⟨tick,hpc⟩ := wt.pc
          rcases waitTarget_cases _ _ _ _ tick with e1 | e1 <;> rw [e1] at hpc
          · have back : UserRun.SlotBacked z.ram 0 :=
              shadowSlot hw sh same fun q hq => thr.backing q (slots q hq)
            have present : Present z.ram := shadowPresent hw sh same fun q hq => thr.ready.present q hq
            obtain ⟨m,ct⟩ := Scanned.writeExactWithRxCheck hw sc stack low hpc small data tree back present
              (C := False) (K := PollServiceKeep) (D := fun _ => False) (J := J)
              (recordTarget (t := t) small tree) (fun f => f.elim)
              (fun f => f.elim) (fun _ hq => pollServiceKeep_kfree hq)
              (fun _ hq => pollServiceKeep_klow hq) (fun k hk => pollServiceKeep_array stack (by omega))
            exact ⟨m,ct.weaken fun _ q => exit_write q⟩
          · exact ⟨_,(HighCert.ATrackC.ofStack
              (Scanned.blockX sc stack
                low hpc) (fun _ hp => pollServiceKeep_kfree hp)).weaken fun _ q => exit_block sc q⟩
        · exact ⟨0,.done (exit_fault ex)⟩
    refine ⟨m4,(p4.history.map (fun _ _ _ _ _ hit => targetTickZero hit)).weaken ?_⟩
    rintro k f ⟨span,_,done⟩
    refine ⟨done,span.fold (fun _ y =>
      Frame (outsideTarget 0 (Direct.HighCert.mask w (view a))) a.cpu.external y.cpu.external)
      before ?_⟩
    exact fun _ _ _ _ prev _ hit => prev.trans (tickOutside hw hit.drop)
  exact ⟨_,plan⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
