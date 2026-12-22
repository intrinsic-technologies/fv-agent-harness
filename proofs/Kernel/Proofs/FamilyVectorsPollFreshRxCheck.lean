import Kernel.Proofs.FamilyVectorsPollRetryRxCheck
import Kernel.Proofs.FamilyVectorsPollFreshEnd
import Kernel.Proofs.FamilyVectorsPollShadow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep WideKeep widen_kfree widen_klow)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (PollAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a c h : PlatformState}
  {t ret : Addr} {i : Fin 16} {l : Nat}

theorem chainZeroX (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (stack : Stack t) (low : ret.toNat < 2^30)
    (small : (count (Direct.HighCert.mask w (view a))).toNat ≤ 32)
    (nzm : Direct.NanoTime.mhz (Direct.HighCert.mask w (view a)).ram ≠ 0)
    (data : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view a)).ram)
    (tree : UserState.Tree (Direct.HighCert.mask w (view a)).ram 0)
    (files : KernelObjects.FdPipe.FdTables a.cpu.external) (bal : FsRun.Balanced a.cpu.external)
    (ends : FsRun.Ends a.cpu.external) (slots : UserRun.SlotBacked a.cpu.external 0)
    (root : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some v → v = 0)
    (st0 : Stage w e a (FrontEnd 0 t ret (Direct.HighCert.mask w (view a))) l c) :
    ∃ n, Resume.PlanCost e sig (SysTransition.PollTickX w e sig base (pollJ 0)) n l c
      (Stage w e a (PollExit 0 t ret (Direct.HighCert.mask w (view a)))) := by
  have mf := Direct.HighCert.mask_frame w (view a)
  have safe := pollJ.protects hw 0
  have dma := pollJ.dma 0
  have nic := pollJ.nic hw 0
  have bb : (bytes (Direct.HighCert.mask w (view a))).toNat ≤ 256 := (bytes_bound _ small).2
  have fr0 : Frame (LowKeep 0) a.cpu.external (Direct.HighCert.mask w (view a)).ram :=
    mf.mono fun q hq => low_unmasked hw (by have := hq.1; omega)
  have scan : ∃ n, Resume.PlanCost e sig (SysTransition.PollTickX w e sig base (pollJ 0)) n l c
      (Stage w e a (ScanEnd 0 t ret (Direct.HighCert.mask w (view a)))) := by
    by_cases zc : count (Direct.HighCert.mask w (view a)) = 0
    · refine ⟨0,.here (Stage.mono st0 fun z q => ?_)⟩
      rcases q with s | f
      · exact Or.inl ⟨0,AtScan.empty s zc⟩
      · exact Or.inr (exit_fault f)
    by_cases off : canNet (Direct.HighCert.mask w (view a)).ram = 0
    · exact Stage.nextX (sig := sig) (S := ScanEnd 0 t ret (Direct.HighCert.mask w (view a)))
        base he hw st0 safe dma nic fun z _ q _ _ _ => by
        rcases q with s | f
        · have fr : Frame (LowKeep 0) a.cpu.external z.ram :=
            fr0.trans (s.frame.mono fun _ hq => low_poll stack hq)
          have dz : (0 : Fin 16) = 0 → canNet z.ram = 0 := fun _ =>
            (s.frame.load (n := 32) (canNet_inside stack)).trans off
          obtain ⟨m,ct⟩ := scanCertDX s stack zc small dz files bal ends fr
          exact ⟨m,ct.weaken fun _ q => Or.inl ⟨_,q.1.1,q.1.2.1⟩⟩
        · exact ⟨0,.done (Or.inr (exit_fault f))⟩
    · refine Stage.casesX (base := base)
        (T1 := fun z => AtScan 0 t ret (Direct.HighCert.mask w (view a)) z)
        (T2 := fun z => ReadFault t ret (Direct.HighCert.mask w (view a)) z)
        st0 (fun z q => q) (fun s => ?_) (fun s => ⟨0,.here (Stage.mono s fun z f =>
          Or.inr (exit_fault f))⟩)
      have s0 : Stage w e a (LoopAt t ret (Direct.HighCert.mask w (view a)) 0) _ _ :=
        Stage.mono s fun z q => ⟨z,q,zc,LoopN.start q zc⟩
      exact loopPlanX (sig := sig) base he hw stack small off files bal ends fr0 _ 0 _ _ rfl
        (Nat.zero_le _) s0
  obtain ⟨m2,p2⟩ := scan
  obtain ⟨m3,p3⟩ := RunGuardCold.Cost.bindVariable p2 fun st =>
    Stage.nextX (S := WaitEnd 0 t ret (Direct.HighCert.mask w (view a)))
      base he hw st safe dma nic fun z _ q _ _ _ => by
      rcases q with ⟨r,pc,sc⟩ | ex
      · exact ⟨_,(HighCert.ATrackC.ofStack (Scanned.waitKX sc stack pc nzm)
          (fun _ hp => widen_kfree hp)).weaken fun _ q => Or.inl ⟨r,z,q⟩⟩
      · exact ⟨0,.done (Or.inr ex)⟩
  obtain ⟨m4,p4⟩ := RunGuardCold.Cost.bindVariable p3 fun st =>
    Stage.next0X (S := PollExit 0 t ret (Direct.HighCert.mask w (view a)))
      base he hw st root safe dma nic fun z y q sh same thr => by
      rcases q with ⟨r,y0,wt⟩ | ex
      · have sc := wt.toScanned
        obtain ⟨tick,hpc⟩ := wt.pc
        rcases waitTarget_cases _ _ _ _ tick with e1 | e1 <;> rw [e1] at hpc
        · have back : UserRun.SlotBacked z.ram 0 :=
            shadowSlot hw sh same fun q hq => thr.backing q (slots q hq)
          have present : Present z.ram := shadowPresent hw sh same fun q hq => thr.ready.present q hq
          obtain ⟨m,ct⟩ := Scanned.writeTameX hw sc stack low hpc small data tree back present
            (C := False) (K := WideKeep) (D := fun _ => False) (J := pollJ 0)
            (fun _ _ _ log => Or.inr (journal_slotStores log)) (fun f => f.elim)
            (fun f => f.elim) (fun _ hq => widen_kfree hq)
            (fun _ hq => widen_klow hq) (fun k hk => widen_array stack (by omega))
          exact ⟨m,ct.weaken fun _ q => exit_write q⟩
        · exact ⟨_,(HighCert.ATrackC.ofStack
            (Scanned.blockX sc stack
              low hpc) (fun _ hp => widen_kfree hp)).weaken fun _ q => exit_block sc q⟩
      · exact ⟨0,.done ex⟩
  exact ⟨_,p4⟩

theorem freshInvalidPlanX (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (pa : PollAt i (view h)) (readyH : HighCert.Ready w e h) (seg : Trap.Segments h)
    (hm : restricted w h.cpu.external) (kc : Direct.SysTransition.kernelCode h.cpu.CS)
    (big : 32 < (count (Direct.HighCert.mask w (view h))).toNat) :
    Resume.PlanCost e sig (SysTransition.PollTickX w e sig base (pollJ i)) 4 l h
      (Stage w e h (PollExit i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h)))) := by
  have stack : Stack 0x123ff18 := ⟨by decide,by decide⟩
  have pam := PollAt.masked hw pa
  have cert : HighCert.ATrackC w True WideKeep (fun _ => False) (pollJ i) 4
      (Direct.HighCert.mask w (view h))
      (PollExit i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h))) :=
    (HighCert.ATrackC.ofStack
      (invalidAtX stack pam.pc pam.top
        pam.cnt pam.word (by decide) big) (fun _ hp => widen_kfree hp)).weaken
      fun _ q => invalidExitAt q
  have plan := SysTransition.segmentTypedXAtK (sig := sig) (k := l) base he hw (.refl _) (.refl _)
    cert (pollJ.protects hw _) readyH seg hm (pollJ.dma _) (pollJ.nic hw _) kc
  refine plan.weaken ?_
  rintro l' c ⟨⟨sp,_,⟨⟨_,res⟩,kc'⟩⟩,hm'⟩
  exact ⟨h,⟨readyH,seg,.refl _,.refl _,.refl _,fun _ hp => hp,hm⟩,
    id,res,hm',kc',Trap.MxKeeps.along sp (fun hit => (SysTransition.CodeCheck.check hit).1.1.2)⟩

theorem freshBodyZeroX (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (pa : PollAt 0 (view h)) (readyH : HighCert.Ready w e h) (seg : Trap.Segments h)
    (hm : restricted w h.cpu.external) (kc : Direct.SysTransition.kernelCode h.cpu.CS)
    (root : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (small : (count (Direct.HighCert.mask w (view h))).toNat ≤ 32)
    (nz : Direct.NanoTime.mhz h.cpu.external ≠ 0)
    (data : Direct.UserMap.LayoutWords h.cpu.external) (tree : UserState.Tree h.cpu.external 0)
    (slots : UserRun.SlotBacked h.cpu.external 0)
    (files : KernelObjects.FdPipe.FdTables h.cpu.external) (bal : FsRun.Balanced h.cpu.external)
    (ends : FsRun.Ends h.cpu.external) :
    ∃ m, Resume.PlanCost e sig (SysTransition.PollTickX w e sig base (pollJ 0)) m l h
      (Stage w e h (PollExit 0 0x123ff18 0x200cae (Direct.HighCert.mask w (view h)))) := by
  have stack : Stack 0x123ff18 := ⟨by decide,by decide⟩
  have mf := Direct.HighCert.mask_frame w (view h)
  have pam := PollAt.masked hw pa
  have datam : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view h)).ram :=
    data.frame (mf.mono fun q hq => by
      unfold UserMap.layoutArea Window at hq
      exact low_unmasked hw (by omega))
  have treem : UserState.Tree (Direct.HighCert.mask w (view h)).ram 0 :=
    tree.frame (mf.mono fun q hq => low_unmasked hw (slot_pages_low _ hq))
  have backm := Direct.HighCert.mask_backed (x := view h) hw slots
  have presentm : Present (Direct.HighCert.mask w (view h)).ram := by
    intro q hq
    rw [mf q (input_unmasked hw hq)]
    exact readyH.present q hq
  have nzm : Direct.NanoTime.mhz (Direct.HighCert.mask w (view h)).ram ≠ 0 := by
    have eq : Direct.NanoTime.mhz (Direct.HighCert.mask w (view h)).ram =
        Direct.NanoTime.mhz h.cpu.external :=
      mf.load (a := 0x20d200) (n := 64) ⟨by decide,by decide,fun q _ hq => low_unmasked hw (by
        simp only [BitVec.reduceToNat] at hq; omega)⟩
    rw [eq]
    exact nz
  have bb : (bytes (Direct.HighCert.mask w (view h))).toNat ≤ 256 := (bytes_bound _ small).2
  obtain ⟨m1,cert⟩ := freshFrontAllX hw stack pam.pc pam.top pam.proc pam.buf pam.cnt pam.tim pam.word
    (by decide) small datam treem backm presentm nzm (C := False) (D := fun _ => False)
    (J := pollJ 0) (fun _ _ _ log => tx_stack stack bb log) (fun f => f.elim)
    (fun f => f.elim) (fun k hk => widen_array stack (by omega))
  have plan := SysTransition.segmentTypedXAtK0 (sig := sig) (k := l) base he hw (.refl _) (.refl _)
    cert (pollJ.protects hw _) readyH seg hm root (pollJ.dma _) (pollJ.nic hw _) kc
  have s1 : Resume.PlanCost e sig (SysTransition.PollTickX w e sig base (pollJ 0)) m1 l h
      (Stage w e h (FrontEnd 0 0x123ff18 0x200cae (Direct.HighCert.mask w (view h)))) := by
    refine plan.weaken ?_
    rintro l' c ⟨⟨sp,_,⟨⟨_,res⟩,kc'⟩⟩,hm',_⟩
    exact ⟨h,⟨readyH,seg,.refl _,.refl _,.refl _,fun _ hp => hp,hm⟩,
      id,res,hm',kc',Trap.MxKeeps.along sp (fun hit => (SysTransition.CodeCheck.check hit).1.2)⟩
  obtain ⟨m2,p2⟩ := RunGuardCold.Cost.bindVariable s1 fun st0 =>
    chainZeroX base he hw stack (by decide) small nzm datam treem files bal ends slots root st0
  exact ⟨_,p2⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
