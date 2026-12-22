import Harness.Proofs.Guarantees.ToolsNonFileFramesPollAttempt
import Harness.Proofs.Guarantees.ToolsNonFileFramesPollZero
import Harness.Proofs.Guarantees.ToolsNonFileFramesPollSlot
import Kernel.Proofs.FamilyVectorsPollReap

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

theorem invalidRetryExact
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) (view x).ram 14 = 30)
    (big : 32 < (count (Direct.HighCert.mask w (view a))).toNat) :
    Resume.PlanCost e sig (SysTransition.PollTickS w e sig b (pollJ (roundSlot first n))) 4 j a
      (StageExact w e a (roundSlot first n) (retrySp idle) 0x20858a) := by
  have hw : valid w := h.facts.boot.1
  have he : EnvValid c6iMetalLayout e := h.facts.boot.2.1
  have st' := retry_stack_cases idle
  have hA := AtRetryHandler.masked hw st' h.atHandler
  have words := masked_words hw (handler_words h.atHandler st' h.outside) h.atHandler.proc
  have readyA : HighCert.Ready w e a :=
    HighCert.Ready.ofImage h.facts.ready h.facts.image h.facts.resources.dma
  have kc : Direct.SysTransition.kernelCode a.cpu.CS := by
    rcases h.facts.origin with ⟨_,ks⟩ | ⟨_,_,ctx⟩
    · exact ks.cs
    · exact .inl ctx.cs
  have cert : HighCert.ATrackS w True WideKeep (fun _ => False) (pollJ (roundSlot first n)) 4
      (Direct.HighCert.mask w (view a))
      (fun z => PollExit (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)) z ∧
        z.ram = (Direct.HighCert.mask w (view a)).ram) :=
    (HighCert.ATrackS.ofStack
      (AtRetryHandler.pollInvalidX hA st' nr
        words big) (fun _ hp => widen_kfree hp)).weaken fun _ q => ⟨invalidExit q,q.2.2.2.2⟩
  have plan := SysTransition.segmentTypedSAtK (sig := sig) (k := j) b he hw (.refl _) (.refl _) cert
    (pollJ.protects hw _) readyA h.facts.segments h.facts.available (pollJ.dma _) (pollJ.nic hw _) kc
  refine plan.weaken ?_
  rintro l c ⟨⟨sp,_,⟨⟨_,res⟩,kc'⟩⟩,hm⟩
  exact invalidExact hw ⟨a,⟨readyA,h.facts.segments,.refl _,.refl _,.refl _,fun _ hp => hp,h.facts.available⟩,
    id,res,hm,kc',Trap.MxKeeps.along sp (fun hit => (SysTransition.CodeCheck.check hit).1.1.1.2)⟩

theorem retryBodyExact
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) (view x).ram 14 = 30)
    (nz : Direct.NanoTime.mhz a.cpu.external ≠ 0) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (RunGuardCold.ParkTick w e sig b) m j a
      (StageExact w e a (roundSlot first n) (retrySp idle) 0x20858a) := by
  by_cases big : 32 < (count (Direct.HighCert.mask w (view a))).toNat
  · exact ⟨4,by decide,(invalidRetryExact h nr big).map fun _ _ _ _ _ hit => hit.1.1⟩
  have small := Nat.le_of_not_gt big
  have hw : valid w := h.facts.boot.1
  have he : EnvValid c6iMetalLayout e := h.facts.boot.2.1
  have stack : Stack (retrySp idle) := retrySp_stack idle
  have mf := Direct.HighCert.mask_frame w (view a)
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
  have nzm : Direct.NanoTime.mhz (Direct.HighCert.mask w (view a)).ram ≠ 0 := by
    have eq : Direct.NanoTime.mhz (Direct.HighCert.mask w (view a)).ram =
        Direct.NanoTime.mhz a.cpu.external :=
      mf.load (a := 0x20d200) (n := 64) ⟨by decide,by decide,fun q _ hq => low_unmasked hw (by
        simp only [BitVec.reduceToNat] at hq; omega)⟩
    rw [eq]
    exact nz

  have slots : UserRun.SlotBacked a.cpu.external (roundSlot first n) := h.facts.common.memory.slots _
  by_cases ne : roundSlot first n = 0
  · obtain ⟨m1,pos,s1⟩ := pollFrontZeroXZ (sig := sig) h nr ne small
    have root := SysTransition.serviceRoot h ne
    rw [ne] at tree slots s1 ⊢
    obtain ⟨m2,path⟩ := RunGuardCold.Cost.bindVariable s1 fun st =>
      chainExactZero b he hw stack (by decide) small nzm data tree h.facts.common.files
        h.facts.common.balanced h.facts.common.ends slots root st
    exact ⟨m1+m2,by omega,path.map fun _ _ _ _ _ hit => hit.1.1⟩
  obtain ⟨m1,pos,p1⟩ := ParkHandler.pollFrontPlanS b he hw h nr ne small dma nic
  have s1 : Resume.PlanCost e sig (SysTransition.PollTickS w e sig b (pollJ (roundSlot first n))) m1 j a
      (Stage w e a (FrontEnd (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)))) := by
    refine p1.weaken ?_
    rintro l c ⟨⟨sp,_,⟨⟨_,res⟩,kc⟩⟩,hm⟩
    exact ⟨a,⟨readyA,h.facts.segments,.refl _,.refl _,.refl _,fun _ hp => hp,h.facts.available⟩,
      id,res,hm,kc,Trap.MxKeeps.along sp (fun hit => (SysTransition.CodeCheck.check hit).1.1.1.2)⟩

  obtain ⟨m2,path⟩ := RunGuardCold.Cost.bindVariable s1 fun st =>
    chainExactSlot b he hw stack (by decide) ne small nzm data tree h.facts.common.files
      h.facts.common.balanced h.facts.common.ends slots st
  exact ⟨m1+m2,by omega,path.map fun _ _ _ _ _ hit => hit.1.1⟩

theorem retryPlanExact
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) (view x).ram 14 = 30)
    (nz : Direct.NanoTime.mhz a.cpu.external ≠ 0) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (RunGuardCold.ParkTick w e sig b) m j a
      (fun l y => RunGuardCold.ParkReturn w e sig b u ret idle flag 30 j a m l y ∧
        Attempt (roundSlot first n) a y) := by
  have hw : valid w := h.facts.boot.1
  have stack : Stack (retrySp idle) := retrySp_stack idle
  have words := masked_words hw (handler_words h.atHandler (retry_stack_cases idle) h.outside)
    h.atHandler.proc
  have buf : (view a).regs[6] = buffer (Direct.HighCert.mask w (view a)) :=
    h.atHandler.first.trans (words 9 (by decide)).symm
  have cnt : (view a).regs[2] = count (Direct.HighCert.mask w (view a)) :=
    h.atHandler.second.trans (words 10 (by decide)).symm
  obtain ⟨m,pos,plan⟩ := retryBodyExact h nr nz
  have tk := Schedule.carry_prior plan.history h.facts.prior
  refine ⟨m,pos,tk.weaken ?_⟩
  rintro l c ⟨⟨sp,le,done⟩,pr⟩
  have att := attempt hw stack (h.facts.image.slots _) buf cnt done
  obtain ⟨d,thr,mx1,res,_,kc,mx2⟩ := done.1
  have full := Through.result thr res
  refine ⟨pollParkReturn h sp le thr res pr (fun v => mx2 (mx1 v)) ?_,att⟩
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

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
