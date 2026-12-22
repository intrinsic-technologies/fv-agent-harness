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

theorem chainExactSlot (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (stack : Stack t) (low : ret.toNat < 2^30) (ne : i ≠ 0)
    (small : (count (Direct.HighCert.mask w (view a))).toNat ≤ 32)
    (nzm : Direct.NanoTime.mhz (Direct.HighCert.mask w (view a)).ram ≠ 0)
    (data : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view a)).ram)
    (tree : UserState.Tree (Direct.HighCert.mask w (view a)).ram i)
    (files : KernelObjects.FdPipe.FdTables a.cpu.external) (bal : FsRun.Balanced a.cpu.external)
    (ends : FsRun.Ends a.cpu.external) (slots : UserRun.SlotBacked a.cpu.external i)
    (st0 : Stage w e a (FrontEnd i t ret (Direct.HighCert.mask w (view a))) l c) :
    ∃ n, Resume.PlanCost e sig (SysTransition.PollTickS w e sig base (pollJ i)) n l c
      (StageExact w e a i t ret) := by
  have mf := Direct.HighCert.mask_frame w (view a)
  have safe := pollJ.protects hw i
  have dma := pollJ.dma i
  have nic := pollJ.nic hw i
  have bb : (bytes (Direct.HighCert.mask w (view a))).toNat ≤ 256 := (bytes_bound _ small).2
  obtain ⟨m2,p2⟩ := Stage.nextS (sig := sig) (S := ScanExact i t ret (Direct.HighCert.mask w (view a)))
      base he hw st0 safe dma nic fun z _ q _ _ _ => by
      rcases q with s | f
      · by_cases zero : count (Direct.HighCert.mask w (view a)) = 0
        · exact ⟨0,.done (Or.inl ⟨0,AtScan.empty s zero⟩)⟩
        · have fr : Frame (LowKeep i) a.cpu.external z.ram :=
            (mf.mono fun q hq => low_unmasked hw (by have := hq.1; omega)).trans
              (s.frame.mono fun q hq => ⟨by
                have := stack.lo
                have := hq.1
                unfold offStack Window
                omega,hq.2⟩)
          obtain ⟨m,ct⟩ := scanCertS s stack zero small ne files
            bal ends fr
          exact ⟨m,ct.weaken fun _ q => Or.inl ⟨_,q.1.1,q.1.2.1⟩⟩
      · exact ⟨0,.done (Or.inr f)⟩
  obtain ⟨m3,p3⟩ := RunGuardCold.Cost.bindVariable p2 fun st =>
    Stage.nextS (S := WaitExact i t ret (Direct.HighCert.mask w (view a)))
      base he hw st safe dma nic fun z _ q _ _ _ => by
      rcases q with ⟨r,pc,sc⟩ | ex
      · exact ⟨_,(HighCert.ATrackS.ofStack (Scanned.waitKX sc stack pc nzm)
          (fun _ hp => widen_kfree hp)).weaken fun _ q => Or.inl ⟨r,z,q⟩⟩
      · exact ⟨0,.done (Or.inr ex)⟩
  obtain ⟨_,plan⟩ := RunGuardCold.Cost.bindVariable (S := StageExact w e a i t ret) p3 fun st => by
    have before := beforeWrite hw stack st
    let J := pollTarget i (Direct.HighCert.mask w (view a))
    have safeJ : Direct.HighCert.Protects w J := fun p v h => safe p v (targetSlot _ _ h)
    have dmaJ : ∀ p v, J p v → ¬ Direct.HighCert.Dma p := fun p v h => dma p v (targetSlot _ _ h)
    have nicJ : ∀ p v, J p v → ¬ NicMemory pin w p := fun p v h => nic p v (targetSlot _ _ h)
    obtain ⟨m4,p4⟩ :=
      Stage.nextS (sig := sig) (S := PollExit i t ret (Direct.HighCert.mask w (view a)))
        base he hw st safeJ dmaJ nicJ fun z y q sh same thr => by
        rcases q with ⟨r,y0,wt⟩ | ex
        · have sc := wt.toScanned
          obtain ⟨tick,hpc⟩ := wt.pc
          rcases waitTarget_cases _ _ _ _ tick with e1 | e1 <;> rw [e1] at hpc
          · have back : UserRun.SlotBacked z.ram i :=
              shadowSlot hw sh same fun q hq => thr.backing q (slots q hq)
            have present : Present z.ram := shadowPresent hw sh same fun q hq => thr.ready.present q hq
            obtain ⟨m,ct⟩ := Scanned.writeExactForCallerSlot hw sc stack low hpc small data tree back present
              (C := True) (K := WideKeep) (D := fun _ => False) (J := J)
              (recordTarget (t := t) small tree) (fun _ => ne)
              (fun _ k hk => service_array stack (by omega)) (fun _ hq => widen_kfree hq)
              (fun _ hq => widen_klow hq) (fun k hk => widen_array stack (by omega))
            exact ⟨m,ct.weaken fun _ q => exit_write q⟩
          · exact ⟨_,(HighCert.ATrackS.ofStack
              (Scanned.blockX sc stack
                low hpc) (fun _ hp => widen_kfree hp)).weaken fun _ q => exit_block sc q⟩
        · exact ⟨0,.done (exit_fault ex)⟩
    refine ⟨m4,(p4.history.map (fun _ _ _ _ _ hit => targetTickSlot hit)).weaken ?_⟩
    rintro k f ⟨span,_,done⟩
    refine ⟨done,span.fold (fun _ y =>
      Frame (outsideTarget i (Direct.HighCert.mask w (view a))) a.cpu.external y.cpu.external)
      before ?_⟩
    exact fun _ _ _ _ prev _ hit => prev.trans (tickOutside hw hit.drop)
  exact ⟨_,plan⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
