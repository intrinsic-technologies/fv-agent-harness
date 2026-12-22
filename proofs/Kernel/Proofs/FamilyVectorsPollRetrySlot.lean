import Kernel.Proofs.FamilyVectorsPollTypedSlot
import Kernel.Proofs.FamilyVectorsPollTracksSlot
import Kernel.Proofs.FamilyVectorsPollFreshRxCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp stateWord)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtRetryHandler procWord saved ParkKeep WideKeep
  widen_kfree widen_klow)
open Kernel.Proofs.Direct.SlotModel.StackCopy (KStack)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a c : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j l : Nat}
  {t : Addr} {i : Fin 16} {xm z y : View} {r : Addr} {m0 : Ram}

open RunGuardCold in
theorem ParkHandler.pollFrontPlanS {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    {u : Option (Fin 16)} {ret : Addr} {idle : Bool} {first n : Nat} {flag : Bool}
    {k : Nat} {x : PlatformState} {j : Nat} {a : PlatformState}
    (p : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (Schedule.roundSlot first n) (view x).ram 14 = 30)
    (ne : Schedule.roundSlot first n ≠ 0)
    (small : (count (Direct.HighCert.mask w (view a))).toNat ≤ 32)
    (dma : ∀ q v, pollJ (Schedule.roundSlot first n) q v → ¬ Direct.HighCert.Dma q)
    (nic : ∀ q v, pollJ (Schedule.roundSlot first n) q v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w q) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (SysTransition.PollTickS w e sig base (pollJ (Schedule.roundSlot first n))) m j a (fun l c =>
      (Span e sig (SysTransition.CodeCheck (fun _ => False) (pollJ (Schedule.roundSlot first n)) w e sig
        (SysTransition.WithRx (SysTransition.TameKcS True WideKeep (fun _ => False) (pollJ (Schedule.roundSlot first n)) w e sig))) j a l c ∧ j + m ≤ l ∧
        ((True ∧ HighCert.TrapResult (fun _ => False) w e a (fun y => ∃ z,
          (AtScan (Schedule.roundSlot first n) (Schedule.retrySp idle) 0x20858a
              (Direct.HighCert.mask w (view a)) z ∨
            ReadFault (Schedule.retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)) z) ∧
          Direct.HighCert.Shadow w z y) c) ∧ Direct.SysTransition.kernelCode c.cpu.CS)) ∧
      restricted w c.cpu.external) := by
  have st' := retry_stack_cases idle
  have st := retrySp_stack idle
  have mf := Direct.HighCert.mask_frame w (view a)
  have hA := AtRetryHandler.masked hw st' p.atHandler
  have words := masked_words hw (handler_words p.atHandler st' p.outside) p.atHandler.proc
  have readyA : HighCert.Ready w e a :=
    HighCert.Ready.ofImage p.facts.ready p.facts.image p.facts.resources.dma
  have data : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view a)).ram :=
    (p.facts.resources.words.1).frame (mf.mono fun q hq => by
      unfold UserMap.layoutArea Window at hq
      exact low_unmasked hw (by omega))
  have tree : UserState.Tree (Direct.HighCert.mask w (view a)).ram (Schedule.roundSlot first n) :=
    (p.facts.image.slots _).frame (mf.mono fun q hq => low_unmasked hw (slot_pages_low _ hq))
  have back := Direct.HighCert.mask_backed (x := view a) hw
    (p.facts.common.memory.slots (Schedule.roundSlot first n))
  have present : Present (Direct.HighCert.mask w (view a)).ram := by
    intro q hq
    rw [mf q (input_unmasked hw hq)]
    exact readyA.present q hq
  have parked : memLoad (Direct.HighCert.mask w (view a)).ram
      (fieldAddr (Schedule.roundSlot first n) 688) 32 = 2 := by
    have px : memLoad (view x).ram (fieldAddr (Schedule.roundSlot first n) 688) 32 = 2 :=
      p.entry.blocked
    have b4 := field_nat (Schedule.roundSlot first n) (off := 688) (by decide)
    have := (Schedule.roundSlot first n).isLt
    have pa : memLoad (view a).ram (fieldAddr (Schedule.roundSlot first n) 688) 32 = 2 := by
      rw [← px]
      refine p.outside.load (n := 32) ⟨by omega,by omega,fun q lo hi => ⟨?_,?_⟩⟩
      · exact Workspace.input (.inl ⟨by omega,by omega⟩)
      · unfold Window
        rcases st' with h | h <;> rw [h] <;> simp only [BitVec.reduceSub,BitVec.reduceToNat] <;>
          omega
    rw [← pa]
    exact mf.load (n := 32) ⟨by omega,by omega,fun q _ hq => low_unmasked hw (by omega)⟩
  have bb : (bytes (Direct.HighCert.mask w (view a))).toNat ≤ 256 := (bytes_bound _ small).2
  obtain ⟨m,cert⟩ := AtRetryHandler.pollFrontAllS hw hA st nr words small data tree back
    present parked (C := True) (K := WideKeep) (D := fun _ => False) (J := pollJ (Schedule.roundSlot first n))
    (fun _ _ _ log => tx_stack st bb log) (fun _ => ne)
    (fun _ k hk => service_array st (by omega)) (fun _ hq => widen_kfree hq)
    (fun _ hq => widen_klow hq) (fun k hk => widen_array st (by omega))
  have pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      exfalso
      cases cert with
      | done q =>
        have pc : (Direct.HighCert.mask w (view a)).pc = 0x208680 := by
          rw [hA.pc,nr]
          rfl
        rcases q with s | f
        · have hs := s.pc
          rw [pc] at hs
          split at hs <;> exact absurd hs (by decide)
        · have hf := f.pc
          rw [pc] at hf
          exact absurd hf (by decide)
    · exact h0
  have kc : Direct.SysTransition.kernelCode a.cpu.CS := by
    rcases p.facts.origin with ⟨_,ks⟩ | ⟨_,_,ctx⟩
    · exact ks.cs
    · exact .inl ctx.cs
  exact ⟨m,pos,SysTransition.segmentTypedSAtK base he hw (.refl _) (.refl _) cert
    (pollJ.protects hw _) readyA p.facts.segments p.facts.available dma nic kc⟩

theorem pollInvalidPlanS
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) (view x).ram 14 = 30)
    (big : 32 < (count (Direct.HighCert.mask w (view a))).toNat) :
    Resume.PlanCost e sig (SysTransition.PollTickS w e sig b (pollJ (roundSlot first n))) 4 j a
      (Stage w e a (PollExit (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)))) := by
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
      (PollExit (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a))) :=
    (HighCert.ATrackS.ofStack
      (AtRetryHandler.pollInvalidX hA st' nr
        words big) (fun _ hp => widen_kfree hp)).weaken fun _ q => invalidExit q
  have plan := SysTransition.segmentTypedSAtK (sig := sig) (k := j) b he hw (.refl _) (.refl _) cert
    (pollJ.protects hw _) readyA h.facts.segments h.facts.available (pollJ.dma _) (pollJ.nic hw _) kc
  refine plan.weaken ?_
  rintro l c ⟨⟨sp,_,⟨⟨_,res⟩,kc'⟩⟩,hm⟩
  exact ⟨a,⟨readyA,h.facts.segments,.refl _,.refl _,.refl _,fun _ hp => hp,h.facts.available⟩,
    id,res,hm,kc',Trap.MxKeeps.along sp (fun hit => (SysTransition.CodeCheck.check hit).1.1.1.2)⟩

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a c : PlatformState}
  {t ret : Addr} {i : Fin 16} {l : Nat}

theorem chainNonzeroS (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (stack : Stack t) (low : ret.toNat < 2^30) (ne : i ≠ 0)
    (small : (count (Direct.HighCert.mask w (view a))).toNat ≤ 32)
    (nzm : Direct.NanoTime.mhz (Direct.HighCert.mask w (view a)).ram ≠ 0)
    (data : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view a)).ram)
    (tree : UserState.Tree (Direct.HighCert.mask w (view a)).ram i)
    (files : KernelObjects.FdPipe.FdTables a.cpu.external) (bal : FsRun.Balanced a.cpu.external)
    (ends : FsRun.Ends a.cpu.external) (slots : UserRun.SlotBacked a.cpu.external i)
    (st0 : Stage w e a (FrontEnd i t ret (Direct.HighCert.mask w (view a))) l c) :
    ∃ n, Resume.PlanCost e sig (SysTransition.PollTickS w e sig base (pollJ i)) n l c
      (Stage w e a (PollExit i t ret (Direct.HighCert.mask w (view a)))) := by
  have mf := Direct.HighCert.mask_frame w (view a)
  have safe := pollJ.protects hw i
  have dma := pollJ.dma i
  have nic := pollJ.nic hw i
  have bb : (bytes (Direct.HighCert.mask w (view a))).toNat ≤ 256 := (bytes_bound _ small).2
  obtain ⟨m2,p2⟩ := Stage.nextS (sig := sig) (S := ScanEnd i t ret (Direct.HighCert.mask w (view a)))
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
      · exact ⟨0,.done (Or.inr (exit_fault f))⟩
  obtain ⟨m3,p3⟩ := RunGuardCold.Cost.bindVariable p2 fun st =>
    Stage.nextS (S := WaitEnd i t ret (Direct.HighCert.mask w (view a)))
      base he hw st safe dma nic fun z _ q _ _ _ => by
      rcases q with ⟨r,pc,sc⟩ | ex
      · exact ⟨_,(HighCert.ATrackS.ofStack (Scanned.waitKX sc stack pc nzm)
          (fun _ hp => widen_kfree hp)).weaken fun _ q => Or.inl ⟨r,z,q⟩⟩
      · exact ⟨0,.done (Or.inr ex)⟩
  obtain ⟨m4,p4⟩ := RunGuardCold.Cost.bindVariable p3 fun st =>
    Stage.nextS (S := PollExit i t ret (Direct.HighCert.mask w (view a)))
      base he hw st safe dma nic fun z y q sh same thr => by
      rcases q with ⟨r,y0,wt⟩ | ex
      · have sc := wt.toScanned
        obtain ⟨tick,hpc⟩ := wt.pc
        rcases waitTarget_cases _ _ _ _ tick with e1 | e1 <;> rw [e1] at hpc
        · have back : UserRun.SlotBacked z.ram i :=
            shadowSlot hw sh same fun q hq => thr.backing q (slots q hq)
          have present : Present z.ram := shadowPresent hw sh same fun q hq => thr.ready.present q hq
          obtain ⟨m,ct⟩ := Scanned.writeTameS hw sc stack low hpc small data tree back present
            (C := True) (K := WideKeep) (D := fun _ => False) (J := pollJ i)
            (fun _ _ _ log => Or.inr (journal_slotStores log)) (fun _ => ne)
            (fun _ k hk => service_array stack (by omega)) (fun _ hq => widen_kfree hq)
            (fun _ hq => widen_klow hq) (fun k hk => widen_array stack (by omega))
          exact ⟨m,ct.weaken fun _ q => exit_write q⟩
        · exact ⟨_,(HighCert.ATrackS.ofStack
            (Scanned.blockX sc stack
              low hpc) (fun _ hp => widen_kfree hp)).weaken fun _ q => exit_block sc q⟩
      · exact ⟨0,.done ex⟩
  exact ⟨_,p4⟩

end

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
