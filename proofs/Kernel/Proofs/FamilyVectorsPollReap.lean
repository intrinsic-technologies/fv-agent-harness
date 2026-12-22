import Kernel.Proofs.FamilyVectorsPollServiceAccess
import Kernel.Proofs.RunGuardPhysicalReclaimEndpoint

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp stateWord)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtRetryHandler procWord saved ParkKeep WideKeep
  widen_kfree widen_klow PollServiceKeep pollServiceKeep_kfree pollServiceKeep_klow)
open Kernel.Proofs.Direct.SlotModel.StackCopy (KStack)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a c : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j l : Nat}
  {t : Addr} {i : Fin 16} {xm z y : View} {r : Addr} {m0 : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem reap_retryPollKept (st : Stack t) {p : Addr} (hp : RunGuardCold.ReapStable p) : RetryPollKept t i p := by
  rcases hp with f | ⟨v,s⟩ | ⟨v,d⟩
  · unfold Window at f
    exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega
  · unfold Window at s
    have := v.isLt
    exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega
  · unfold ProcessRun.fdBytes Window at d
    have := v.isLt
    exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega

theorem Stage.finishReap {T : Check} {m : Nat}
    (proj : ∀ {k a c o}, T k a c o → RunGuardCold.ParkTick w e sig b k a c o)
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (plan : Resume.PlanCost e sig T m j a
      (Stage w e a (PollExit (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a))))) :
    Resume.PlanCost e sig T m j a (fun l y =>
      RunGuardCold.ParkReturn w e sig b u ret idle flag 30 j a m l y ∧
        Frame RunGuardCold.ReapStable a.cpu.external y.cpu.external) := by
  have hw : valid w := h.facts.boot.1
  have stack : Stack (retrySp idle) := retrySp_stack idle
  have tk := Schedule.carry_prior plan.history h.facts.prior
  refine tk.weaken ?_
  rintro l c ⟨⟨sp,le,⟨d,thr,mx1,res,_,kc,mx2⟩⟩,pr⟩
  have full := Through.result thr res
  have kept : Frame (RetryPollKept (retrySp idle) (roundSlot first n)) a.cpu.external c.cpu.external := by
    obtain ⟨_,_,_,_,_,_,y,⟨z,done,sh⟩,_,stable⟩ := full
    exact pollActual hw done sh stable
  refine ⟨pollParkReturn h (sp.map fun _ _ _ _ _ hit => proj hit) le thr res pr
    (fun v => mx2 (mx1 v)) ?_,kept.mono fun _ hp => reap_retryPollKept stack hp⟩
  rcases h.facts.origin with ⟨r,ks⟩ | ⟨hu,r,ctx⟩
  · exact .inl ⟨r,SysTransition.KernelState.ofTrapResult ks full kc⟩
  · obtain ⟨ready,_,kept,dk,caches,backing,y,⟨z,done,sh⟩,_,stable⟩ := full
    have fr := pollActual hw done sh stable
    have ss : c.cpu.SS = a.cpu.SS := by
      rcases ctx.ss with k0 | ⟨old,n0⟩
      · exact (caches.ss k0).trans k0.symm
      · exact (caches.null old n0).trans n0.symm
    exact .inr ⟨hu,r,ctx.transfer ready.toReady (fun p hp => backing p (h.facts.back p hp))
      kept dk (caches.cs ctx.cs) ss (fr.mono fun _ => retryPollKept_boot stack)⟩

theorem pollStrongZeroDeniedXZR
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) (view x).ram 14 = 30)
    (zero : roundSlot first n = 0)
    (small : (count (Direct.HighCert.mask w (view a))).toNat ≤ 32)
    (nz : Direct.NanoTime.mhz a.cpu.external ≠ 0)
    (deny : canNet (Direct.HighCert.mask w (view a)).ram = 0) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (SysTransition.PollTickXZ w e sig b (pollJ (roundSlot first n))) m j a
      (fun l y => RunGuardCold.ParkReturn w e sig b u ret idle flag 30 j a m l y ∧
        Frame RunGuardCold.ReapStable a.cpu.external y.cpu.external) := by
  have hw : valid w := h.facts.boot.1
  have he : EnvValid c6iMetalLayout e := h.facts.boot.2.1
  have stack : Stack (retrySp idle) := retrySp_stack idle
  have mf := Direct.HighCert.mask_frame w (view a)
  have safe := pollJ.protects hw (roundSlot first n)
  have dma := pollJ.dma (roundSlot first n)
  have nic := pollJ.nic hw (roundSlot first n)
  have root := SysTransition.serviceRoot h zero
  have data : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view a)).ram :=
    (h.facts.resources.words.1).frame (mf.mono fun q hq => by
      unfold UserMap.layoutArea Window at hq
      exact low_unmasked hw (by omega))
  have tree : UserState.Tree (Direct.HighCert.mask w (view a)).ram (roundSlot first n) :=
    (h.facts.image.slots _).frame (mf.mono fun q hq => low_unmasked hw (slot_pages_low _ hq))
  have nzm : Direct.NanoTime.mhz (Direct.HighCert.mask w (view a)).ram ≠ 0 := by
    have eq : Direct.NanoTime.mhz (Direct.HighCert.mask w (view a)).ram =
        Direct.NanoTime.mhz a.cpu.external :=
      mf.load (a := 0x20d200) (n := 64) ⟨by decide,by decide,fun q _ hq => low_unmasked hw (by
        simp only [BitVec.reduceToNat] at hq; omega)⟩
    rw [eq]
    exact nz
  obtain ⟨m1,pos,s1⟩ := pollFrontZeroXZ h nr zero small
  obtain ⟨m2,p2⟩ := RunGuardCold.Cost.bindVariable s1 fun st =>
    Stage.nextXZ (S := ScanEnd (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)))
      b he hw st safe dma nic fun z _ q _ _ _ => by
      rcases q with s | f
      · by_cases zc : count (Direct.HighCert.mask w (view a)) = 0
        · exact ⟨0,.done (Or.inl ⟨0,AtScan.empty s zc⟩)⟩
        · have fr : Frame (LowKeep (roundSlot first n)) a.cpu.external z.ram :=
            (mf.mono fun q hq => low_unmasked hw (by have := hq.1; omega)).trans
              (s.frame.mono fun q hq => ⟨by
                have := stack.lo
                have := hq.1
                unfold offStack Window
                omega,hq.2⟩)
          have dz : roundSlot first n = 0 → canNet z.ram = 0 := fun _ =>
            (s.frame.load (n := 32) (canNet_inside stack)).trans deny
          obtain ⟨m,ct⟩ := scanCertDXZ s stack zc small dz h.facts.common.files
            h.facts.common.balanced h.facts.common.ends fr
          exact ⟨m,ct.weaken fun _ q => Or.inl ⟨_,q.1.1,q.1.2.1⟩⟩
      · exact ⟨0,.done (Or.inr (exit_fault f))⟩
  obtain ⟨m3,p3⟩ := RunGuardCold.Cost.bindVariable p2 fun st =>
    Stage.nextXZ (S := WaitEnd (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)))
      b he hw st safe dma nic fun z _ q _ _ _ => by
      rcases q with ⟨r,pc,sc⟩ | ex
      · exact ⟨_,(HighCert.ATrackC.ofStack (Scanned.waitKX sc stack pc nzm)
          (fun _ hp => pollServiceKeep_kfree hp)).weaken fun _ q => Or.inl ⟨r,z,q⟩⟩
      · exact ⟨0,.done (Or.inr ex)⟩
  obtain ⟨m4,p4⟩ := RunGuardCold.Cost.bindVariable p3 fun st =>
    Stage.next0XZ (S := PollExit (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)))
      b he hw st root safe dma nic fun z y q sh same thr => by
      rcases q with ⟨r,y0,wt⟩ | ex
      · have sc := wt.toScanned
        obtain ⟨tick,hpc⟩ := wt.pc
        rcases waitTarget_cases _ _ _ _ tick with e1 | e1 <;> rw [e1] at hpc
        · have back : UserRun.SlotBacked z.ram (roundSlot first n) :=
            shadowSlot hw sh same fun q hq => thr.backing q (h.facts.common.memory.slots _ q hq)
          have present : Present z.ram := shadowPresent hw sh same fun q hq => thr.ready.present q hq
          have bb : (bytes (Direct.HighCert.mask w (view a))).toNat ≤ 256 := (bytes_bound _ small).2
          obtain ⟨m,ct⟩ := Scanned.writeTameX hw sc stack (by decide) hpc small data tree back present
            (C := False) (K := PollServiceKeep) (D := fun _ => False) (J := pollJ (roundSlot first n))
            (fun _ _ _ log => Or.inr (journal_slotStores log)) (fun f => f.elim)
            (fun f => f.elim) (fun _ hq => pollServiceKeep_kfree hq)
            (fun _ hq => pollServiceKeep_klow hq) (fun k hk => pollServiceKeep_array stack (by omega))
          exact ⟨m,ct.weaken fun _ q => exit_write q⟩
        · exact ⟨_,(HighCert.ATrackC.ofStack
            (Scanned.blockX sc stack
              (by decide) hpc) (fun _ hp => pollServiceKeep_kfree hp)).weaken fun _ q => exit_block sc q⟩
      · exact ⟨0,.done ex⟩
  exact ⟨m1+m2+m3+m4,by omega,Stage.finishReap (fun hit => hit.1.1) h p4⟩

theorem pollStrongZeroNicXZR
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) (view x).ram 14 = 30)
    (zero : roundSlot first n = 0)
    (small : (count (Direct.HighCert.mask w (view a))).toNat ≤ 32)
    (nz : Direct.NanoTime.mhz a.cpu.external ≠ 0)
    (on : canNet (Direct.HighCert.mask w (view a)).ram ≠ 0) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (SysTransition.PollTickXZ w e sig b (pollJ (roundSlot first n))) m j a
      (fun l y => RunGuardCold.ParkReturn w e sig b u ret idle flag 30 j a m l y ∧
        Frame RunGuardCold.ReapStable a.cpu.external y.cpu.external) := by
  have hw : valid w := h.facts.boot.1
  have he : EnvValid c6iMetalLayout e := h.facts.boot.2.1
  have stack : Stack (retrySp idle) := retrySp_stack idle
  have mf := Direct.HighCert.mask_frame w (view a)
  have safe := pollJ.protects hw (roundSlot first n)
  have dma := pollJ.dma (roundSlot first n)
  have nic := pollJ.nic hw (roundSlot first n)
  have root := SysTransition.serviceRoot h zero
  have data : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view a)).ram :=
    (h.facts.resources.words.1).frame (mf.mono fun q hq => by
      unfold UserMap.layoutArea Window at hq
      exact low_unmasked hw (by omega))
  have tree : UserState.Tree (Direct.HighCert.mask w (view a)).ram (roundSlot first n) :=
    (h.facts.image.slots _).frame (mf.mono fun q hq => low_unmasked hw (slot_pages_low _ hq))
  have nzm : Direct.NanoTime.mhz (Direct.HighCert.mask w (view a)).ram ≠ 0 := by
    have eq : Direct.NanoTime.mhz (Direct.HighCert.mask w (view a)).ram =
        Direct.NanoTime.mhz a.cpu.external :=
      mf.load (a := 0x20d200) (n := 64) ⟨by decide,by decide,fun q _ hq => low_unmasked hw (by
        simp only [BitVec.reduceToNat] at hq; omega)⟩
    rw [eq]
    exact nz
  obtain ⟨m1,pos,s1⟩ := pollFrontZeroXZ h nr zero small
  have fr0 : Frame (LowKeep (roundSlot first n)) a.cpu.external
      (Direct.HighCert.mask w (view a)).ram :=
    mf.mono fun q hq => low_unmasked hw (by have := hq.1; omega)
  rw [zero] at fr0
  obtain ⟨m2,p2⟩ := RunGuardCold.Cost.bindVariable
      (S := Stage w e a (ScanEnd (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a))))
      s1 fun st => by
    by_cases zc : count (Direct.HighCert.mask w (view a)) = 0
    · refine ⟨0,.here (Stage.mono st fun z q => ?_)⟩
      rcases q with s | f
      · exact Or.inl ⟨0,AtScan.empty s zc⟩
      · exact Or.inr (exit_fault f)
    · refine Stage.casesXZ (base := b)
        (T1 := fun z => AtScan (roundSlot first n) (retrySp idle) 0x20858a
          (Direct.HighCert.mask w (view a)) z)
        (T2 := fun z => ReadFault (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)) z)
        st (fun z q => q) (fun s => ?_) (fun s => ⟨0,.here (Stage.mono s fun z f =>
          Or.inr (exit_fault f))⟩)
      have s0 : Stage w e a (LoopAt (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)) 0) _ _ :=
        Stage.mono s fun z q => by rw [zero] at q; exact ⟨z,q,zc,LoopN.start q zc⟩
      have lp := loopPlanXZ (sig := sig) b he hw stack small on h.facts.common.files h.facts.common.balanced
        h.facts.common.ends fr0 _ 0 _ _ rfl (Nat.zero_le _) s0
      rw [zero]
      exact lp
  obtain ⟨m3,p3⟩ := RunGuardCold.Cost.bindVariable p2 fun st =>
    Stage.nextXZ (S := WaitEnd (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)))
      b he hw st safe dma nic fun z _ q _ _ _ => by
      rcases q with ⟨r,pc,sc⟩ | ex
      · exact ⟨_,(HighCert.ATrackC.ofStack (Scanned.waitKX sc stack pc nzm)
          (fun _ hp => pollServiceKeep_kfree hp)).weaken fun _ q => Or.inl ⟨r,z,q⟩⟩
      · exact ⟨0,.done (Or.inr ex)⟩
  obtain ⟨m4,p4⟩ := RunGuardCold.Cost.bindVariable p3 fun st =>
    Stage.next0XZ (S := PollExit (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)))
      b he hw st root safe dma nic fun z y q sh same thr => by
      rcases q with ⟨r,y0,wt⟩ | ex
      · have sc := wt.toScanned
        obtain ⟨tick,hpc⟩ := wt.pc
        rcases waitTarget_cases _ _ _ _ tick with e1 | e1 <;> rw [e1] at hpc
        · have back : UserRun.SlotBacked z.ram (roundSlot first n) :=
            shadowSlot hw sh same fun q hq => thr.backing q (h.facts.common.memory.slots _ q hq)
          have present : Present z.ram := shadowPresent hw sh same fun q hq => thr.ready.present q hq
          have bb : (bytes (Direct.HighCert.mask w (view a))).toNat ≤ 256 := (bytes_bound _ small).2
          obtain ⟨m,ct⟩ := Scanned.writeTameX hw sc stack (by decide) hpc small data tree back present
            (C := False) (K := PollServiceKeep) (D := fun _ => False) (J := pollJ (roundSlot first n))
            (fun _ _ _ log => Or.inr (journal_slotStores log)) (fun f => f.elim)
            (fun f => f.elim) (fun _ hq => pollServiceKeep_kfree hq)
            (fun _ hq => pollServiceKeep_klow hq) (fun k hk => pollServiceKeep_array stack (by omega))
          exact ⟨m,ct.weaken fun _ q => exit_write q⟩
        · exact ⟨_,(HighCert.ATrackC.ofStack
            (Scanned.blockX sc stack
              (by decide) hpc) (fun _ hp => pollServiceKeep_kfree hp)).weaken fun _ q => exit_block sc q⟩
      · exact ⟨0,.done ex⟩
  exact ⟨m1+m2+m3+m4,by omega,Stage.finishReap (fun hit => hit.1.1) h p4⟩

theorem pollStrongZeroXZR
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) (view x).ram 14 = 30)
    (zero : roundSlot first n = 0)
    (nz : Direct.NanoTime.mhz a.cpu.external ≠ 0) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (SysTransition.PollTickXZ w e sig b (pollJ (roundSlot first n))) m j a
      (fun l y => RunGuardCold.ParkReturn w e sig b u ret idle flag 30 j a m l y ∧
        Frame RunGuardCold.ReapStable a.cpu.external y.cpu.external) := by
  by_cases big : 32 < (count (Direct.HighCert.mask w (view a))).toNat
  · exact ⟨4,by decide,Stage.finishReap (fun hit => hit.1.1) h (pollInvalidPlanXZ h nr big)⟩
  by_cases off : canNet (Direct.HighCert.mask w (view a)).ram = 0
  · exact pollStrongZeroDeniedXZR h nr zero (by omega) nz off
  · exact pollStrongZeroNicXZR h nr zero (by omega) nz off

theorem pollStrongNonzeroSR
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) (view x).ram 14 = 30)
    (ne : roundSlot first n ≠ 0)
    (small : (count (Direct.HighCert.mask w (view a))).toNat ≤ 32)
    (nz : Direct.NanoTime.mhz a.cpu.external ≠ 0) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (SysTransition.PollTickS w e sig b (pollJ (roundSlot first n))) m j a
      (fun l y => RunGuardCold.ParkReturn w e sig b u ret idle flag 30 j a m l y ∧
        Frame RunGuardCold.ReapStable a.cpu.external y.cpu.external) := by
  have hw : valid w := h.facts.boot.1
  have he : EnvValid c6iMetalLayout e := h.facts.boot.2.1
  have stack : Stack (retrySp idle) := retrySp_stack idle
  have st' := retry_stack_cases idle
  have mf := Direct.HighCert.mask_frame w (view a)
  have safe := pollJ.protects hw (roundSlot first n)
  have dma := pollJ.dma (roundSlot first n)
  have nic := pollJ.nic hw (roundSlot first n)
  have readyA : HighCert.Ready w e a :=
    HighCert.Ready.ofImage h.facts.ready h.facts.image h.facts.resources.dma
  have data : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view a)).ram :=
    (h.facts.resources.words.1).frame (mf.mono fun q hq => by
      unfold UserMap.layoutArea Window at hq
      exact low_unmasked hw (by omega))
  have tree : UserState.Tree (Direct.HighCert.mask w (view a)).ram (roundSlot first n) :=
    (h.facts.image.slots _).frame (mf.mono fun q hq => low_unmasked hw (slot_pages_low _ hq))
  have bb : (bytes (Direct.HighCert.mask w (view a))).toNat ≤ 256 := (bytes_bound _ small).2
  have nzm : Direct.NanoTime.mhz (Direct.HighCert.mask w (view a)).ram ≠ 0 := by
    have eq : Direct.NanoTime.mhz (Direct.HighCert.mask w (view a)).ram =
        Direct.NanoTime.mhz a.cpu.external :=
      mf.load (a := 0x20d200) (n := 64) ⟨by decide,by decide,fun q _ hq => low_unmasked hw (by
        simp only [BitVec.reduceToNat] at hq; omega)⟩
    rw [eq]
    exact nz
  obtain ⟨m1,pos,p1⟩ := ParkHandler.pollFrontPlanS b he hw h nr ne small dma nic
  have s1 : Resume.PlanCost e sig (SysTransition.PollTickS w e sig b (pollJ (roundSlot first n))) m1 j a
      (Stage w e a (FrontEnd (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)))) := by
    refine p1.weaken ?_
    rintro l c ⟨⟨sp,_,⟨⟨_,res⟩,kc⟩⟩,hm⟩
    exact ⟨a,⟨readyA,h.facts.segments,.refl _,.refl _,.refl _,fun _ hp => hp,h.facts.available⟩,
      id,res,hm,kc,Trap.MxKeeps.along sp (fun hit => (SysTransition.CodeCheck.check hit).1.1.1.2)⟩
  obtain ⟨m2,p2⟩ := RunGuardCold.Cost.bindVariable s1 fun st =>
    Stage.nextS (S := ScanEnd (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)))
      b he hw st safe dma nic fun z _ q _ _ _ => by
      rcases q with s | f
      · by_cases zero : count (Direct.HighCert.mask w (view a)) = 0
        · exact ⟨0,.done (Or.inl ⟨0,AtScan.empty s zero⟩)⟩
        · have fr : Frame (LowKeep (roundSlot first n)) a.cpu.external z.ram :=
            (mf.mono fun q hq => low_unmasked hw (by have := hq.1; omega)).trans
              (s.frame.mono fun q hq => ⟨by
                have := stack.lo
                have := hq.1
                unfold offStack Window
                omega,hq.2⟩)
          obtain ⟨m,ct⟩ := scanCertS s stack zero small ne h.facts.common.files
            h.facts.common.balanced h.facts.common.ends fr
          exact ⟨m,ct.weaken fun _ q => Or.inl ⟨_,q.1.1,q.1.2.1⟩⟩
      · exact ⟨0,.done (Or.inr (exit_fault f))⟩
  obtain ⟨m3,p3⟩ := RunGuardCold.Cost.bindVariable p2 fun st =>
    Stage.nextS (S := WaitEnd (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)))
      b he hw st safe dma nic fun z _ q _ _ _ => by
      rcases q with ⟨r,pc,sc⟩ | ex
      · exact ⟨_,(HighCert.ATrackS.ofStack (Scanned.waitKX sc stack pc nzm)
          (fun _ hp => widen_kfree hp)).weaken fun _ q => Or.inl ⟨r,z,q⟩⟩
      · exact ⟨0,.done (Or.inr ex)⟩
  obtain ⟨m4,p4⟩ := RunGuardCold.Cost.bindVariable p3 fun st =>
    Stage.nextS (S := PollExit (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)))
      b he hw st safe dma nic fun z y q sh same thr => by
      rcases q with ⟨r,y0,wt⟩ | ex
      · have sc := wt.toScanned
        obtain ⟨tick,hpc⟩ := wt.pc
        rcases waitTarget_cases _ _ _ _ tick with e1 | e1 <;> rw [e1] at hpc
        · have back : UserRun.SlotBacked z.ram (roundSlot first n) :=
            shadowSlot hw sh same fun q hq => thr.backing q (h.facts.common.memory.slots _ q hq)
          have present : Present z.ram := shadowPresent hw sh same fun q hq => thr.ready.present q hq
          obtain ⟨m,ct⟩ := Scanned.writeTameS hw sc stack (by decide) hpc small data tree back present
            (C := True) (K := WideKeep) (D := fun _ => False) (J := pollJ (roundSlot first n))
            (fun _ _ _ log => Or.inr (journal_slotStores log)) (fun _ => ne)
            (fun _ k hk => service_array stack (by omega)) (fun _ hq => widen_kfree hq)
            (fun _ hq => widen_klow hq) (fun k hk => widen_array stack (by omega))
          exact ⟨m,ct.weaken fun _ q => exit_write q⟩
        · exact ⟨_,(HighCert.ATrackS.ofStack
            (Scanned.blockX sc stack
              (by decide) hpc) (fun _ hp => widen_kfree hp)).weaken fun _ q => exit_block sc q⟩
      · exact ⟨0,.done ex⟩
  exact ⟨m1+m2+m3+m4,by omega,Stage.finishReap (fun hit => hit.1.1) h p4⟩

theorem pollStrongSlotSR
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) (view x).ram 14 = 30)
    (ne : roundSlot first n ≠ 0)
    (nz : Direct.NanoTime.mhz a.cpu.external ≠ 0) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (SysTransition.PollTickS w e sig b (pollJ (roundSlot first n))) m j a
      (fun l y => RunGuardCold.ParkReturn w e sig b u ret idle flag 30 j a m l y ∧
        Frame RunGuardCold.ReapStable a.cpu.external y.cpu.external) := by
  by_cases big : 32 < (count (Direct.HighCert.mask w (view a))).toNat
  · exact ⟨4,by decide,Stage.finishReap (fun hit => hit.1.1) h (pollInvalidPlanS h nr big)⟩
  · exact pollStrongNonzeroSR h nr ne (by omega) nz

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveAccess VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem pollServiceParkReap :
    ∀ {w e sig b start u ret idle first n flag k x j a},
      Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut VisitInvariant w e sig b start j a →
      RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a →
      procWord (Schedule.roundSlot first n) x.cpu.external 14 = 30 →
      (Schedule.roundSlot first n = 0 → (30 : Addr).toNat ∈ [0,1,2,3,30] →
        Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j) →
      ∃ m, 0 < m ∧ Resume.PlanCost e sig (RunGuardCold.PhysicalParkTick VisitInvariant w e sig b) m j a
        (fun l y => RunGuardCold.ParkReturn w e sig b u ret idle flag 30 j a m l y ∧
          Frame RunGuardCold.ReapStable a.cpu.external y.cpu.external) := by
  intro w e sig b start u ret idle first n flag k x j a cut h nr blocked
  have act := cut.actual
  subst a
  have cal := (cut.extra h.facts.seen).calibrated
  have nic := Borrow.Poll.pollJ.nic (w := w) cut.boot.1 (Schedule.roundSlot first n)
  by_cases zero : Schedule.roundSlot first n = 0
  · obtain ⟨m,pos,plan⟩ := Borrow.Poll.pollStrongZeroXZR h nr zero cal.nonzero
    have bl := blocked zero (by decide)
    refine ⟨m,pos,(pollPhysicalPlan cut.boot cut.covered h.facts.common.device h.facts.registered
      cut.balance cal cut.held plan (fun hit => hit.drop) nic
      (fun _ span _ _ => .inr (.inl (NetRun.ServiceRetry.ofSpan h zero (.inr nr) span
        fun path => (pollSlot0Blocked h bl path).2.2)))).map
      fun _ _ _ _ _ hit => ⟨hit.1,hit.2.1.1⟩⟩
  · obtain ⟨m,pos,plan⟩ := Borrow.Poll.pollStrongSlotSR h nr zero cal.nonzero
    refine ⟨m,pos,(pollPhysicalPlan cut.boot cut.covered h.facts.common.device h.facts.registered
      cut.balance cal cut.held plan (fun hit => hit.drop) nic
      (fun _ span edge hit => PollTickS.access cut.boot edge hit (pollBackedS h span).2.2)).map
      fun _ _ _ _ _ hit => ⟨hit.1,hit.2.1.1⟩⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
