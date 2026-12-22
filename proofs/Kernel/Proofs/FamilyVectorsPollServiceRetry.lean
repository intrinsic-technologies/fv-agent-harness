import Kernel.Proofs.FamilyVectorsPollServiceFrame
import Kernel.Proofs.FamilyVectorsPollRetryRxCheck

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.StackCopy
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp stateWord)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtRetryHandler procWord saved ParkKeep PollServiceKeep
  pollServiceKeep_kfree pollServiceKeep_klow)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.Schedule (procAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a c : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j l : Nat}
  {t : Addr} {i : Fin 16} {xm z y : View} {r : Addr} {m0 : Ram}

theorem scanCertDXZ {ret : Addr} (h : AtScan i t ret xm z) (st : Stack t)
    (ne : count xm ≠ 0) (small : (count xm).toNat ≤ 32) (deny : i = 0 → canNet z.ram = 0)
    (tables : KernelObjects.FdPipe.FdTables m0) (bal : FsRun.Balanced m0) (ends : FsRun.Ends m0)
    (fr : Frame (LowKeep i) m0 z.ram) :
    ∃ n, HighCert.ATrackC w True PollServiceKeep (fun _ => False) (pollJ i) n z (fun y =>
      (y.pc = 0x20886a ∧ Scanned i t ret y.regs[15] xm y ∧
        Frame (fun p => ¬ RevField t p) z.ram y.ram) ∧ Direct.HighCert.Backing z.ram y.ram) := by
  have goods : ∀ j < (count xm).toNat, PipeGood i t j z.ram := fun j _ =>
    pipeGoodP (P := LowKeep i) (fun p _ hi dl => ⟨hi,dl⟩) tables bal ends fr
  exact ⟨_,ATrackC.backed (HighCert.ATrackC.ofStack
    (AtScan.scanDeniedX h st ne small
      deny goods) (fun _ hp => pollServiceKeep_kfree hp))⟩

theorem plainCertXZ (st : Stack t) (small : (count xm).toNat ≤ 32)
    (tables : KernelObjects.FdPipe.FdTables m0) (bal : FsRun.Balanced m0) (ends : FsRun.Ends m0)
    (fr0 : Frame (LowKeep 0) m0 xm.ram)
    (hz : (LoopAt t ret xm j z ∧ j < (count xm).toNat) ∧ fdWord t j z.ram ≠ 0x400) :
    ∃ n, HighCert.ATrackC w True PollServiceKeep (fun _ => False) (pollJ 0) n z (LoopAt t ret xm (j+1)) := by
  obtain ⟨⟨⟨y0,s,ne,lp⟩,hj⟩,net⟩ := hz
  have hk : j < 32 := by omega
  have head : Head t j z := ⟨by rw [lp.pc,ite_eq_right (by omega)],lp.bp,lp.idx hj⟩
  have good : PipeGood 0 t j z.ram :=
    pipeGoodP (P := LowKeep 0) (fun _ _ hi dl => ⟨hi,dl⟩) tables bal ends (loop_low st fr0 s lp)
  refine ⟨_,(HighCert.ATrackC.ofStack
    (Head.stepX head st hk lp.proc net good)
    (fun _ hp => pollServiceKeep_kfree hp)).weaken fun z' sp => ⟨y0,s,ne,?_,?_,fun _ => sp.idx,?_,?_,?_,?_⟩⟩
  · have inj := bump_inj (Nat.lt_of_le_of_lt small (by decide))
      (Nat.lt_of_le_of_lt (show j+1 ≤ 32 by omega) (by decide))
    rw [sp.pc,lp.size]
    by_cases e : j + 1 = (count xm).toNat
    · rw [ite_eq_left (inj.mpr e.symm),ite_eq_left e]
    · rw [ite_eq_right (fun h => e (inj.mp h).symm),ite_eq_right e]
  · exact (sp.keep 5 (by decide) (by decide)).trans lp.bp
  · exact (sp.keep 13 (by decide) (by decide)).trans lp.size
  · exact (sp.keep 4 (by decide) (by decide)).trans lp.sp
  · exact (sp.keep 14 (by decide) (by decide)).trans lp.proc
  · exact lp.frame.trans (sp.frame.mono fun _ hp => hp.1)

theorem callCertXZ (st : Stack t) (small : (count xm).toNat ≤ 32) (on : canNet xm.ram ≠ 0)
    (hz : NetAt t ret xm j z) :
    ∃ n, HighCert.ATrackC w True PollServiceKeep (fun _ => False) (pollJ 0) n z (RxReturnedOrTesting t ret xm j) := by
  have hz' := hz
  obtain ⟨⟨⟨y0,s,ne,lp⟩,hj⟩,isnet⟩ := hz
  have hk : j < 32 := by omega
  have head : Head t j z := ⟨by rw [lp.pc,ite_eq_right (by omega)],lp.bp,lp.idx hj⟩
  have on_z : canNet z.ram ≠ 0 := by
    have e : canNet z.ram = canNet xm.ram :=
      (lp.frame.load (low_inside st (by decide) (by decide))).trans (s.frame.load (canNet_inside st))
    rw [e]; exact on
  have flag : ∀ z1 : View, z1.ram = memStore z.ram (t-352) (0x2087b9 : Addr) →
      memLoad z1.ram 0x62a9d8 32 = memLoad z.ram 0x62a9d8 32 := fun z1 e => by
    rw [e]; exact (frame_call st _).load (low_inside st (by decide) (by decide))
  obtain ⟨lo,hi⟩ := t352 st
  by_cases offl : memLoad z.ram 0x62a9d8 32 = 0
  · refine ⟨_,(HighCert.ATrackC.ofStack ((netCallKX head st hk lp.proc isnet on_z lp.sp).pbind (m := 4)
      fun z1 q => (rxOfflineKX q.1 q.2.1 (by rw [flag z1 q.2.2.2.2]; exact offl)).pweaken
        fun z' r => (⟨z1,q,r⟩ : ∃ z1, NicReadyCall t z z1 ∧ NetRun.Ready.Returned (t-352) 0x2087b9 z1 z'))
      (fun _ hp => pollServiceKeep_kfree hp)).weaken fun z' h => ?_⟩
    obtain ⟨z1,q,r⟩ := h
    exact ⟨z,z1,hz',q,Or.inl r⟩
  · refine ⟨_,(HighCert.ATrackC.ofStack ((netCallKX head st hk lp.proc isnet on_z lp.sp).pbind (m := 9)
      fun z1 q => (rxStartKX q.1 q.2.1 (by rw [flag z1 q.2.2.2.2]; exact offl) lo hi).pweaken
        fun z' r => (⟨z1,q,r⟩ : ∃ z1, NicReadyCall t z z1 ∧ NetRun.Ready.AtTest (t-352) z1 z'))
      (fun _ hp => pollServiceKeep_kfree hp)).weaken fun z' h => ?_⟩
    obtain ⟨z1,q,r⟩ := h
    exact ⟨z,z1,hz',q,Or.inr r⟩

theorem retCertXZ {z' : View} (hz : RxReturnedOrTested t ret xm j z') :
    ∃ n, HighCert.ATrackC w True PollServiceKeep (fun _ => False) (pollJ 0) n z' (RxReadyReturned t ret xm j) := by
  obtain ⟨z,z1,hn,n1,r|⟨z2,at2,pc',regs',ram'⟩⟩ := hz
  · exact ⟨0,.done ⟨z,z1,hn,n1,r⟩⟩
  · have pu : NetRun.Ready.Pushed (t-352) z1 z' :=
      ⟨by rw [regs']; exact at2.sp,by rw [regs']; exact at2.keep,by rw [ram']; exact at2.mem⟩
    exact ⟨5,(HighCert.ATrackC.ofStack
      (rxReturnX n1.2.1 pc' pu)
      (fun _ hp => pollServiceKeep_kfree hp)).weaken fun _ r => ⟨z,z1,hn,n1,r⟩⟩

theorem txCertXZ (st : Stack t) (small : (count xm).toNat ≤ 32) {z' : View} (hz : RxReadyReturned t ret xm j z') :
    ∃ n, HighCert.ATrackC w True PollServiceKeep (fun _ => False) (pollJ 0) n z' (LoopAt t ret xm (j+1)) := by
  obtain ⟨z,z1,⟨⟨⟨y0,s,ne,lp⟩,hj⟩,_⟩,⟨_,_,k1,_,ram1⟩,r⟩ := hz
  have hk : j < 32 := by omega
  obtain ⟨lo,hi⟩ := t352 st
  have sp' : z'.regs[4] = t - 344 := ret_sp rfl r
  have f1 : Frame (NicFrame t) z.ram z1.ram := by rw [ram1]; exact frame_call st _
  refine ⟨_,(HighCert.ATrackC.ofStack ((rxDoneCallKX st r.pc sp').pbind (m := 7 + (7+(1+5)))
    fun z3 q => (txSpaceKX q.1 q.2.1 lo hi).pbind (m := 7+(1+5)) fun z4 r4 => ?_)
    (fun _ hp => pollServiceKeep_kfree hp))⟩
  have bp4 : z4.regs[5] = t - 8 := (r4.keep 5 (by decide) (by decide)).trans
    ((q.2.2.2.1 5 (by decide) (by decide)).trans ((r.keep 5 (by decide) (by decide)).trans
      ((k1 5 (by decide) (by decide)).trans lp.bp)))
  have idx4 : z4.regs[12] = bump j := (r4.keep 12 (by decide) (by decide)).trans
    ((q.2.2.2.1 12 (by decide) (by decide)).trans ((r.keep 12 (by decide) (by decide)).trans
      ((k1 12 (by decide) (by decide)).trans (lp.idx hj))))
  have f3 : Frame (NicFrame t) z'.ram z3.ram := by rw [q.2.2.2.2.2]; exact frame_call st _
  have f4 : Frame (NicFrame t) y0.ram z4.ram :=
    lp.frame.trans (f1.trans ((frame_ret st rfl r).trans (f3.trans (frame_ret st rfl r4))))
  have n80 : (t-80).toNat = t.toNat-80 := st.down 80 (by decide)
  have inS : Inside (NicFrame t) (t-80) (64/8) := by
    have := st.lo
    have := st.hi
    refine ⟨by rw [n80]; omega,by rw [n80]; omega,fun p plo phi => ⟨?_,?_⟩⟩
    · rintro ⟨i,hi,e|e⟩ <;> rw [n80] at plo phi <;> omega
    · unfold Window; rw [n80] at plo phi; omega
  have spill : memLoad z4.ram (t-80) 64 = count xm :=
    (f4.load inS).trans (Direct.WordAt.read (s.args.size ne))
  have cb : count xm = bump (count xm).toNat := by unfold bump; simp
  refine (txDoneKX st hk r4.pc bp4 idx4).pweaken fun z5 p5 => ⟨y0,s,ne,?_,?_,fun _ => ?_,?_,?_,?_,?_⟩
  · have iff : count xm = bump (j+1) ↔ j + 1 = (count xm).toNat := by
      constructor
      · intro h
        have h2 := congrArg BitVec.toNat h
        rw [bump,addr_nat (by omega)] at h2
        omega
      · intro h
        rw [cb,← h]
    rw [p5.1,spill,bump_succ]
    by_cases e : j + 1 = (count xm).toNat
    · rw [ite_eq_left (iff.mpr e),ite_eq_left e]
    · rw [ite_eq_right (fun h => e (iff.mp h)),ite_eq_right e]
  · exact (p5.2.2.2.2.1 5 (by decide) (by decide)).trans bp4
  · exact p5.2.1.trans (bump_succ j)
  · exact p5.2.2.1.trans (spill.trans cb)
  · exact (p5.2.2.2.2.1 4 (by decide) (by decide)).trans (ret_sp rfl r4)
  · exact p5.2.2.2.1.trans ((r4.keep 13 (by decide) (by decide)).trans (q.2.2.1.trans
      ((r.keep 14 (by decide) (by decide)).trans ((k1 14 (by decide) (by decide)).trans lp.proc))))
  · obtain ⟨v,ram5⟩ := p5.2.2.2.2.2
    exact f4.trans (by rw [ram5]; exact frame_rev st hk v)

variable [Kernel.Proofs.NetworkConfig]

theorem pollInvalidPlanXZ
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) (view x).ram 14 = 30)
    (big : 32 < (count (Direct.HighCert.mask w (view a))).toNat) :
    Resume.PlanCost e sig (SysTransition.PollTickXZ w e sig b (pollJ (roundSlot first n))) 4 j a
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
  have cert : HighCert.ATrackC w True PollServiceKeep (fun _ => False) (pollJ (roundSlot first n)) 4
      (Direct.HighCert.mask w (view a))
      (PollExit (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a))) :=
    (HighCert.ATrackC.ofStack
      (AtRetryHandler.pollInvalidX hA st' nr
        words big) (fun _ hp => pollServiceKeep_kfree hp)).weaken fun _ q => invalidExit q
  have plan := SysTransition.segmentTypedXAtKZ (sig := sig) (k := j) b he hw (.refl _) (.refl _) cert
    (pollJ.protects hw _) readyA h.facts.segments h.facts.available (pollJ.dma _) (pollJ.nic hw _) kc
  refine plan.weaken ?_
  rintro l c ⟨⟨sp,_,⟨⟨_,res⟩,kc'⟩⟩,hm⟩
  exact ⟨a,⟨readyA,h.facts.segments,.refl _,.refl _,.refl _,fun _ hp => hp,h.facts.available⟩,
    id,res,hm,kc',Trap.MxKeeps.along sp (fun hit => (SysTransition.CodeCheck.check hit).1.1.2)⟩

theorem pollFrontZeroXZ
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) (view x).ram 14 = 30)
    (zero : roundSlot first n = 0)
    (small : (count (Direct.HighCert.mask w (view a))).toNat ≤ 32) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (SysTransition.PollTickXZ w e sig b (pollJ (roundSlot first n))) m j a
      (Stage w e a (FrontEnd (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)))) := by
  have hw : valid w := h.facts.boot.1
  have he : EnvValid c6iMetalLayout e := h.facts.boot.2.1
  have st' := retry_stack_cases idle
  have st := retrySp_stack idle
  have mf := Direct.HighCert.mask_frame w (view a)
  have hA := AtRetryHandler.masked hw st' h.atHandler
  have words := masked_words hw (handler_words h.atHandler st' h.outside) h.atHandler.proc
  have readyA : HighCert.Ready w e a :=
    HighCert.Ready.ofImage h.facts.ready h.facts.image h.facts.resources.dma
  have data : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view a)).ram :=
    (h.facts.resources.words.1).frame (mf.mono fun q hq => by
      unfold UserMap.layoutArea Window at hq
      exact low_unmasked hw (by omega))
  have tree : UserState.Tree (Direct.HighCert.mask w (view a)).ram (roundSlot first n) :=
    (h.facts.image.slots _).frame (mf.mono fun q hq => low_unmasked hw (slot_pages_low _ hq))
  have back := Direct.HighCert.mask_backed (x := view a) hw
    (h.facts.common.memory.slots (roundSlot first n))
  have present : Present (Direct.HighCert.mask w (view a)).ram := by
    intro q hq
    rw [mf q (input_unmasked hw hq)]
    exact readyA.present q hq
  have parked : memLoad (Direct.HighCert.mask w (view a)).ram
      (fieldAddr (roundSlot first n) 688) 32 = 2 := by
    have px : memLoad (view x).ram (fieldAddr (roundSlot first n) 688) 32 = 2 :=
      h.entry.blocked
    have b4 := field_nat (roundSlot first n) (off := 688) (by decide)
    have := (roundSlot first n).isLt
    have pa : memLoad (view a).ram (fieldAddr (roundSlot first n) 688) 32 = 2 := by
      rw [← px]
      refine h.outside.load (n := 32) ⟨by omega,by omega,fun q lo hi => ⟨?_,?_⟩⟩
      · exact Workspace.input (.inl ⟨by omega,by omega⟩)
      · unfold Window
        rcases st' with h | h <;> rw [h] <;> simp only [BitVec.reduceSub,BitVec.reduceToNat] <;>
          omega
    rw [← pa]
    exact mf.load (n := 32) ⟨by omega,by omega,fun q _ hq => low_unmasked hw (by omega)⟩
  have bb : (bytes (Direct.HighCert.mask w (view a))).toNat ≤ 256 := (bytes_bound _ small).2
  have kc : Direct.SysTransition.kernelCode a.cpu.CS := by
    rcases h.facts.origin with ⟨_,ks⟩ | ⟨_,_,ctx⟩
    · exact ks.cs
    · exact .inl ctx.cs
  obtain ⟨m,cert⟩ := AtRetryHandler.pollFrontAllX hw hA st nr words small data tree back
    present parked (C := False) (K := PollServiceKeep) (D := fun _ => False) (J := pollJ (roundSlot first n))
    (fun _ _ _ log => tx_stack st bb log) (fun f => f.elim)
    (fun f => f.elim) (fun _ hq => pollServiceKeep_kfree hq)
    (fun _ hq => pollServiceKeep_klow hq) (fun k hk => pollServiceKeep_array st (by omega))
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
  have plan := SysTransition.segmentTypedXAtK0Z (sig := sig) (k := j) b he hw (.refl _) (.refl _) cert
    (pollJ.protects hw _) readyA h.facts.segments h.facts.available
    (SysTransition.serviceRoot h zero) (pollJ.dma _) (pollJ.nic hw _) kc
  refine ⟨m,pos,plan.weaken ?_⟩
  rintro l c ⟨⟨sp,_,⟨⟨_,res⟩,kc'⟩⟩,hm,_⟩
  exact ⟨a,⟨readyA,h.facts.segments,.refl _,.refl _,.refl _,fun _ hp => hp,h.facts.available⟩,
    id,res,hm,kc',Trap.MxKeeps.along sp (fun hit => (SysTransition.CodeCheck.check hit).1.2)⟩

theorem entryPlanXZ (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (st : Stack t) (small : (count xm).toNat ≤ 32) (on : canNet xm.ram ≠ 0)
    (tables : KernelObjects.FdPipe.FdTables m0) (bal : FsRun.Balanced m0) (ends : FsRun.Ends m0)
    (fr0 : Frame (LowKeep 0) m0 xm.ram) {i : Nat} (hj : i < (count xm).toNat)
    (stg : Stage w e a (LoopAt t ret xm i) l c) :
    ∃ n, Resume.PlanCost e sig (SysTransition.PollTickXZ w e sig base (pollJ 0)) n l c
      (Stage w e a (LoopAt t ret xm (i+1))) := by
  have safe := pollJ.protects hw 0
  have dma := pollJ.dma 0
  have nic := pollJ.nic hw 0
  refine Stage.casesXZ (T1 := fun z => (LoopAt t ret xm i z ∧ i < (count xm).toNat) ∧ fdWord t i z.ram ≠ 0x400)
    (T2 := NetAt t ret xm i) stg (fun z q => by
      by_cases isnet : fdWord t i z.ram = 0x400
      · exact Or.inr ⟨⟨q,hj⟩,isnet⟩
      · exact Or.inl ⟨⟨q,hj⟩,isnet⟩) (fun s => ?_) (fun s => ?_)
  · exact Stage.nextXZ base he hw s safe dma nic fun z _ q _ _ _ =>
      plainCertXZ st small tables bal ends fr0 q
  obtain ⟨n1,p1⟩ := Stage.nextXZ (sig := sig) (S := RxReturnedOrTesting t ret xm i) base he hw s safe dma nic fun z _ q _ _ _ =>
    callCertXZ st small on q
  obtain ⟨n2,p2⟩ := RunGuardCold.Cost.bindVariable (S := Stage w e a (RxReturnedOrTested t ret xm i)) p1 fun st1 =>
    Stage.casesXZ (base := base)
      (T1 := fun z' => ∃ z z1, NetAt t ret xm i z ∧ NicReadyCall t z z1 ∧
        NetRun.Ready.Returned (t-352) 0x2087b9 z1 z')
      (T2 := fun z' => ∃ z z1, NetAt t ret xm i z ∧ NicReadyCall t z z1 ∧ NetRun.Ready.AtTest (t-352) z1 z')
      st1 (fun z' ⟨z,z1,hn,n1,r⟩ => r.elim (fun r => Or.inl ⟨z,z1,hn,n1,r⟩)
        (fun r => Or.inr ⟨z,z1,hn,n1,r⟩))
      (fun s1 => ⟨0,.here (Stage.mono s1 fun _ ⟨z,z1,hn,n1,r⟩ => ⟨z,z1,hn,n1,Or.inl r⟩)⟩)
      (fun s2 => by
        obtain ⟨n3,p3⟩ := Stage.phaseXZ (sig := sig) base he hw s2 fun _ ⟨_,_,_,_,at2⟩ => ⟨at2.pc,at2.rcx⟩
        refine ⟨n3,p3.weaken ?_⟩
        rintro _ _ st3
        exact Stage.mono st3 fun z' ⟨z2,⟨z,z1,hn,n1,at2⟩,pc,regs,ram⟩ =>
          ⟨z,z1,hn,n1,Or.inr ⟨z2,at2,pc,regs,ram⟩⟩)
  obtain ⟨n3,p3⟩ := RunGuardCold.Cost.bindVariable (S := Stage w e a (RxReadyReturned t ret xm i)) p2 fun st2 =>
    Stage.nextXZ base he hw st2 safe dma nic fun _ _ q _ _ _ => retCertXZ q
  obtain ⟨n4,p4⟩ := RunGuardCold.Cost.bindVariable (S := Stage w e a (LoopAt t ret xm (i+1))) p3
    fun st3 => Stage.nextXZ base he hw st3 safe dma nic fun _ _ q _ _ _ => txCertXZ st small q
  exact ⟨_,p4⟩

theorem loopPlanXZ (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (st : Stack t) (small : (count xm).toNat ≤ 32) (on : canNet xm.ram ≠ 0)
    (tables : KernelObjects.FdPipe.FdTables m0) (bal : FsRun.Balanced m0) (ends : FsRun.Ends m0)
    (fr0 : Frame (LowKeep 0) m0 xm.ram) :
    ∀ r i l c, (count xm).toNat - i = r → i ≤ (count xm).toNat → Stage w e a (LoopAt t ret xm i) l c →
      ∃ n, Resume.PlanCost e sig (SysTransition.PollTickXZ w e sig base (pollJ 0)) n l c
        (Stage w e a (ScanEnd 0 t ret xm)) := by
  intro r
  induction r with
  | zero =>
    intro i l c hr hle stg
    have hi : i = (count xm).toNat := by omega
    rw [hi] at stg
    exact ⟨0,.here (Stage.mono stg fun z ⟨y0,s,_,lp⟩ =>
      Or.inl ⟨_,(LoopN.finish s st lp).1,(LoopN.finish s st lp).2⟩)⟩
  | succ r ih =>
    intro i l c hr hle stg
    have hj : i < (count xm).toNat := by omega
    obtain ⟨n1,p1⟩ := entryPlanXZ base he hw st small on tables bal ends fr0 hj stg
    obtain ⟨n2,p2⟩ := RunGuardCold.Cost.bindVariable (S := Stage w e a (ScanEnd 0 t ret xm)) p1
      fun st1 => ih (i+1) _ _ (by omega) (by omega) st1
    exact ⟨_,p2⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
