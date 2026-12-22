import Kernel.Proofs.FamilyVectorsPollCertsRxCheck
import Kernel.Proofs.FamilyVectorsPollNicCerts
import Kernel.Proofs.FamilyVectorsPollFreshFront
import Kernel.Proofs.FamilyVectorsPollZero
import Kernel.Proofs.SlotCopyRxCheck

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec
set_option autoImplicit false

variable {x : View} {Q R : View → Prop} {n m : Nat}

theorem SCertX.pbind (h : SCertX n x Q) (next : ∀ y, Q y → SCertX m y R) : SCertX (n+m) x R :=
  RulesX.bind h next

theorem SCertX.pweaken (h : SCertX n x Q) (f : ∀ y, Q y → R y) : SCertX n x R :=
  RulesX.bind (m := 0) h fun y hy => .done (f y hy)

theorem SCertX.pbacked (h : SCertX n x Q) :
    SCertX n x (fun y => Q y ∧ Direct.HighCert.Backing x.ram y.ram) := by
  induction h with
  | done q => exact .done ⟨q,fun _ hp => hp⟩
  | @issue _ u _ _ op site ip g stores tm _ ih =>
    exact .issue site ip g stores tm fun sample => (ih sample).pweaken fun _ r =>
      ⟨r.1,fun p hp => r.2 p (ProcRecovery.effectBacked u (op.eval u sample) p hp)⟩

end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.StackCopy
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtRetryHandler procWord saved ParkKeep WideKeep
  widen_kfree widen_klow)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.Schedule (procAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem AtScan.scanDeniedX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.AtScan.scanDenied := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.AtScan.scanDenied
theorem Scanned.waitKX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.waitK := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.waitK
theorem Scanned.blockX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.block := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.block
theorem AtRetryHandler.pollInvalidX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.AtRetryHandler.pollInvalid := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.AtRetryHandler.pollInvalid
theorem Head.stepX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Head.step := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Head.step
theorem netCallKX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.netCallK := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.netCallK
theorem rxOfflineKX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.rxOfflineK := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.rxOfflineK
theorem rxStartKX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.rxStartK := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.rxStartK
theorem rxDoneCallKX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.rxDoneCallK := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.rxDoneCallK
theorem txSpaceKX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.txSpaceK := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.txSpaceK
theorem txDoneKX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.txDoneK := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.txDoneK
theorem rxReturnX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.NetRun.Ready.rxReturn := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.NetRun.Ready.rxReturn
theorem freshFetchKX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.freshFetchK := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.freshFetchK
theorem Fetch.loadedX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Fetch.loaded := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Fetch.loaded
theorem startKX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.startK := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.startK
theorem Fetch.faultX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Fetch.fault := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Fetch.fault
theorem invalidAtX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.invalidAt := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.invalidAt
theorem AtRetryHandler.pollFetchKX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.AtRetryHandler.pollFetchK := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.AtRetryHandler.pollFetchK
theorem Loaded.scanRetryKX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Loaded.scanRetryK := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Loaded.scanRetryK
theorem Scanned.writeEntryKX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.writeEntryK := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.writeEntryK
theorem WriteCall.finishX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.WriteCall.finish := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.WriteCall.finish
theorem check_stateX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.check_state := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.check_state
theorem check_signX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.check_sign := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.check_sign
theorem infinite_timeoutX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.infinite_timeout := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.infinite_timeout
theorem finite_timeoutX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.finite_timeout := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.finite_timeout
theorem pollCall2086edX : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.pollCall2086ed := @Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.pollCall2086ed

variable {w : InitialWorld} {i : Fin 16} {t ret sp v : Addr} {xm z x y xs a : View} {j k : Nat}
  {m0 m : Ram} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem ATrackC.backed {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {n : Nat}
    {x : View} {Q : View → Prop} (h : HighCert.ATrackC w C K D J n x Q) :
    HighCert.ATrackC w C K D J n x (fun y => Q y ∧ Direct.HighCert.Backing x.ram y.ram) := by
  induction h with
  | done q => exact .done ⟨q,fun _ hp => hp⟩
  | @issue _ u _ _ op site ip g st tm _ ih =>
    exact .issue site ip g st tm fun sample => (ih sample).weaken fun _ r =>
      ⟨r.1,fun p hp => r.2 p (ProcRecovery.effectBacked u (op.eval u sample) p hp)⟩
  | @memory _ u _ _ op site pub priv ip g jr st tm _ ih =>
    exact .memory site pub priv ip g jr st tm fun sample => (ih sample).weaken fun _ r =>
      ⟨r.1,fun p hp => r.2 p (ProcRecovery.effectBacked u (op.eval u sample) p hp)⟩

theorem Fetch.copyInX (hw : valid w) {t ret : Addr} {x : View} (st : Stack t)
    (small : (count x).toNat ≤ 32)
    (tree : UserState.Tree x.ram i) (back : UserRun.SlotBacked x.ram i) (present : Present x.ram)
    {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (jrec : ∀ m a v, Direct.UserCopy.Bulk.journal false m i (buffer x) (t-344) (bytes x).toNat a v →
      J a v)
    (ci : C → i ≠ 0)
    (cp : C → ∀ n, n < (bytes x).toNat →
      ¬ Kernel.Spec.PageTable.privatePage.contains (t-344 + bump n))
    (kfree : ∀ p, K p → ¬ KStack p) (klow : ∀ p, K p → p.toNat < 2^32)
    (kq : ∀ n, n < (bytes x).toNat → ¬ K (t-344 + bump n)) :
    ∃ n, ∀ {y : View}, Fetch i t ret x y → Direct.HighCert.Backing x.ram y.ram →
      HighCert.ATrackC w C K D J n y
        (Direct.UserCopy.Bulk.Result false i (buffer x) (t-344) (bytes x) (t-424) 0x2086cb y) := by
  obtain ⟨n,run⟩ := UserCopy.Bulk.copyInX hw x.ram i (buffer x) (bytes x)
  have bb : (bytes x).toNat ≤ 256 := (bytes_bound _ small).2
  have := st.lo
  have := st.hi
  have lt : (344 : Addr) ≤ t := BitVec.le_def.mpr (by change 344 ≤ t.toNat; omega)
  have d : (t-344).toNat = t.toNat - 344 := BitVec.toNat_sub_of_le lt
  refine ⟨n,fun {y} h keep => ?_⟩
  have low := h.low st small tree back present keep
  have hu : Direct.UserCopy.Bulk.user (!false) y = t-344 := by
    simp [Direct.UserCopy.Bulk.user,h.kernel]
  exact (run h.req (fun _ _ => hu ▸ low.buffers D false) (fun _ _ => jrec y.ram) ci cp kfree klow kq
    (fun _ _ => HighCert.OffKey.low hw (by rw [d]; omega))).toC

theorem scanCertX {xm z : View} {ret : Addr} (h : AtScan i t ret xm z) (st : Stack t)
    (ne : count xm ≠ 0) (small : (count xm).toNat ≤ 32) (ni : i ≠ 0)
    (tables : KernelObjects.FdPipe.FdTables m0) (bal : FsRun.Balanced m0) (ends : FsRun.Ends m0)
    (fr : Frame (LowKeep i) m0 z.ram) :
    ∃ n, HighCert.ATrackC w True WideKeep (fun _ => False) (pollJ i) n z (fun y =>
      (y.pc = 0x20886a ∧ Scanned i t ret y.regs[15] xm y ∧
        Frame (fun p => ¬ RevField t p) z.ram y.ram) ∧ Direct.HighCert.Backing z.ram y.ram) := by
  have goods : ∀ j < (count xm).toNat, PipeGood i t j z.ram := fun j _ =>
    pipeGoodP (P := LowKeep i) (fun p _ hi dl => ⟨hi,dl⟩) tables bal ends fr
  exact ⟨_,ATrackC.backed (HighCert.ATrackC.ofStack
    (AtScan.scanDeniedX h st ne small
      (fun z0 => (ni z0).elim) goods) (fun _ hp => widen_kfree hp))⟩

theorem scanCertDX {ret : Addr} (h : AtScan i t ret xm z) (st : Stack t)
    (ne : count xm ≠ 0) (small : (count xm).toNat ≤ 32) (deny : i = 0 → canNet z.ram = 0)
    (tables : KernelObjects.FdPipe.FdTables m0) (bal : FsRun.Balanced m0) (ends : FsRun.Ends m0)
    (fr : Frame (LowKeep i) m0 z.ram) :
    ∃ n, HighCert.ATrackC w True WideKeep (fun _ => False) (pollJ i) n z (fun y =>
      (y.pc = 0x20886a ∧ Scanned i t ret y.regs[15] xm y ∧
        Frame (fun p => ¬ RevField t p) z.ram y.ram) ∧ Direct.HighCert.Backing z.ram y.ram) := by
  have goods : ∀ j < (count xm).toNat, PipeGood i t j z.ram := fun j _ =>
    pipeGoodP (P := LowKeep i) (fun p _ hi dl => ⟨hi,dl⟩) tables bal ends fr
  exact ⟨_,ATrackC.backed (HighCert.ATrackC.ofStack
    (AtScan.scanDeniedX h st ne small
      deny goods) (fun _ hp => widen_kfree hp))⟩

theorem plainCertX (st : Stack t) (small : (count xm).toNat ≤ 32)
    (tables : KernelObjects.FdPipe.FdTables m0) (bal : FsRun.Balanced m0) (ends : FsRun.Ends m0)
    (fr0 : Frame (LowKeep 0) m0 xm.ram)
    (hz : (LoopAt t ret xm j z ∧ j < (count xm).toNat) ∧ fdWord t j z.ram ≠ 0x400) :
    ∃ n, HighCert.ATrackC w True WideKeep (fun _ => False) (pollJ 0) n z (LoopAt t ret xm (j+1)) := by
  obtain ⟨⟨⟨y0,s,ne,lp⟩,hj⟩,net⟩ := hz
  have hk : j < 32 := by omega
  have head : Head t j z := ⟨by rw [lp.pc,ite_eq_right (by omega)],lp.bp,lp.idx hj⟩
  have good : PipeGood 0 t j z.ram :=
    pipeGoodP (P := LowKeep 0) (fun _ _ hi dl => ⟨hi,dl⟩) tables bal ends (loop_low st fr0 s lp)
  refine ⟨_,(HighCert.ATrackC.ofStack
    (Head.stepX head st hk lp.proc net good)
    (fun _ hp => widen_kfree hp)).weaken fun z' sp => ⟨y0,s,ne,?_,?_,fun _ => sp.idx,?_,?_,?_,?_⟩⟩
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

theorem callCertX (st : Stack t) (small : (count xm).toNat ≤ 32) (on : canNet xm.ram ≠ 0)
    (hz : NetAt t ret xm j z) :
    ∃ n, HighCert.ATrackC w True WideKeep (fun _ => False) (pollJ 0) n z (RxReturnedOrTesting t ret xm j) := by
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
      (fun _ hp => widen_kfree hp)).weaken fun z' h => ?_⟩
    obtain ⟨z1,q,r⟩ := h
    exact ⟨z,z1,hz',q,Or.inl r⟩
  · refine ⟨_,(HighCert.ATrackC.ofStack ((netCallKX head st hk lp.proc isnet on_z lp.sp).pbind (m := 9)
      fun z1 q => (rxStartKX q.1 q.2.1 (by rw [flag z1 q.2.2.2.2]; exact offl) lo hi).pweaken
        fun z' r => (⟨z1,q,r⟩ : ∃ z1, NicReadyCall t z z1 ∧ NetRun.Ready.AtTest (t-352) z1 z'))
      (fun _ hp => widen_kfree hp)).weaken fun z' h => ?_⟩
    obtain ⟨z1,q,r⟩ := h
    exact ⟨z,z1,hz',q,Or.inr r⟩

theorem retCertX {z' : View} (hz : RxReturnedOrTested t ret xm j z') :
    ∃ n, HighCert.ATrackC w True WideKeep (fun _ => False) (pollJ 0) n z' (RxReadyReturned t ret xm j) := by
  obtain ⟨z,z1,hn,n1,r|⟨z2,at2,pc',regs',ram'⟩⟩ := hz
  · exact ⟨0,.done ⟨z,z1,hn,n1,r⟩⟩
  · have pu : NetRun.Ready.Pushed (t-352) z1 z' :=
      ⟨by rw [regs']; exact at2.sp,by rw [regs']; exact at2.keep,by rw [ram']; exact at2.mem⟩
    exact ⟨5,(HighCert.ATrackC.ofStack
      (rxReturnX n1.2.1 pc' pu)
      (fun _ hp => widen_kfree hp)).weaken fun _ r => ⟨z,z1,hn,n1,r⟩⟩

theorem txCertX (st : Stack t) (small : (count xm).toNat ≤ 32) {z' : View} (hz : RxReadyReturned t ret xm j z') :
    ∃ n, HighCert.ATrackC w True WideKeep (fun _ => False) (pollJ 0) n z' (LoopAt t ret xm (j+1)) := by
  obtain ⟨z,z1,⟨⟨⟨y0,s,ne,lp⟩,hj⟩,_⟩,⟨_,_,k1,_,ram1⟩,r⟩ := hz
  have hk : j < 32 := by omega
  obtain ⟨lo,hi⟩ := t352 st
  have sp' : z'.regs[4] = t - 344 := ret_sp rfl r
  have f1 : Frame (NicFrame t) z.ram z1.ram := by rw [ram1]; exact frame_call st _
  refine ⟨_,(HighCert.ATrackC.ofStack ((rxDoneCallKX st r.pc sp').pbind (m := 7 + (7+(1+5)))
    fun z3 q => (txSpaceKX q.1 q.2.1 lo hi).pbind (m := 7+(1+5)) fun z4 r4 => ?_)
    (fun _ hp => widen_kfree hp))⟩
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

theorem Chosen.storeTX (h : Chosen v x y) (proc : x.regs[14] = procAddr i) :
    HighCert.ATrackC w C WideKeep D J 1 y (fun z => z.pc = 0x20870f ∧ KeepsRegs [1] x.regs z.regs ∧
      z.ram = memStore x.ram (deadlineAddr i) v) := by
  have p := (h.keep 14 (by decide) (by decide)).trans proc
  refine .issue ip208708 h.pc ?_ (fun _ => ?_) ((tameX_of_tame (tame_auto ip208708 bool_true_rfl mxField_rfl) bool_true_rfl).tameC _)
    (fun _ => ?_)
  all_goals try s_norm [p,h.cx,h.ram]
  · exact proc_inside i (off := 768) (k := 8) (by decide)
  · exact store_widen i (field_nat i (by decide)) (by decide)
  · exact .done ⟨by change y.pc + 7#64 = _; rw [h.pc]; rfl,h.keep,rfl⟩

theorem set_deadlineTX (st : Stack t) (ip : x.pc = 0x2086de) (proc : x.regs[14] = procAddr i)
    (sp : x.regs[4] = t-344) (nz : Direct.NanoTime.mhz x.ram ≠ 0) :
    HighCert.ATrackC w C WideKeep D J (deadlineCost i x.ram x.regs[12]) x (Timed i t x) := by
  have kf : ∀ p, WideKeep p → ¬ KStack p := fun _ hp => widen_kfree hp
  have branch := check_stateX ip proc
  unfold deadlineCost
  by_cases parked : memLoad x.ram (fieldAddr i 688) 32 = 2
  · rw [ite_eq_left parked] at branch ⊢
    refine (HighCert.ATrackC.ofStack branch kf).weaken fun y h => ⟨h.pc,?_,?_,0,?_⟩
    · rw [h.regs]; exact .refl _ _
    · rw [h.ram]; exact .refl _
    · rw [h.ram,deadlineValue,ite_eq_left parked]
  rw [ite_eq_right parked] at branch ⊢
  have sign : SCertX 4 x (Decision (if (x.regs[12].setWidth 32).msb then 0x208701 else 0x2086ed) x) := by
    apply branch.pbind (m := 2)
    intro y h
    apply (check_signX h.pc).pweaken
    intro z d
    exact ⟨by rw [d.pc,h.regs],d.regs.trans h.regs,d.ram.trans h.ram⟩
  by_cases neg : (x.regs[12].setWidth 32).msb = true
  · rw [ite_eq_left neg] at sign ⊢
    refine ((HighCert.ATrackC.ofStack (sign.pbind (m := 1) fun y s =>
      (infinite_timeoutX s.pc).pweaken fun z hz =>
        (⟨y,s,hz⟩ : ∃ y, Decision 0x208701 x y ∧ Chosen 0xffffffffffffffff y z)) kf).bind (k := 1)
      fun z hz => ?_ :)
    obtain ⟨y,s,hz⟩ := hz
    have p : y.regs[14] = procAddr i := by rw [s.regs,proc]
    refine (Chosen.storeTX hz p).weaken ?_
    rintro u ⟨pc,keep,write⟩
    refine ⟨pc,?_,?_,0,?_⟩
    · rw [← s.regs]; exact keep.mono (by simp)
    · rw [write,s.ram]; exact clock_store i (.refl _) _
    · rw [deadlineValue,ite_eq_right parked,ite_eq_left neg,deadline,write,s.ram,word64_at]
  · rw [ite_eq_right neg] at sign ⊢
    have := st.lo
    have := st.hi
    refine ((HighCert.ATrackC.ofStack (sign.pbind (m := 19 + 4) fun y s =>
      (pollCall2086edX (t := t) s.pc (by rw [s.regs,sp]) (by omega) (by omega)
        (by rw [s.ram]; exact nz)).pbind fun z c => (finite_timeoutX
          (Exists.choose_spec c).pc).pweaken fun u hu =>
        (⟨y,s,z,_,Exists.choose_spec c,hu⟩ : ∃ y, Decision 0x2086ed x y ∧ ∃ z tick,
          Direct.NanoTime.CallPost (t-368) 0x2086f2 y tick z ∧
          Chosen (interval z.regs[12] + z.regs[0]) z u)) kf).bind (k := 1) fun u hu => ?_ :)
    obtain ⟨y,s,z,tick,c,hz⟩ := hu
    have p : z.regs[14] = procAddr i := by rw [c.regs 14 (by decide) (by decide),s.regs,proc]
    have time : z.regs[12] = x.regs[12] := by rw [c.regs 12 (by decide) (by decide),s.regs]
    have fr : Frame (fun p => ¬ Window (t-368).toNat 24 p) x.ram z.ram := s.ram ▸ c.frame
    refine (Chosen.storeTX hz p).weaken ?_
    rintro v ⟨pc,keep,write⟩
    refine ⟨pc,?_,?_,tick,?_⟩
    · rw [← s.regs]
      exact c.regs.trans (keep.mono (by simp))
    · rw [write]
      exact clock_store i fr _
    · rw [deadlineValue,ite_eq_right parked,ite_eq_right neg,deadline,write,word64_at,time,c.ax,s.ram]
      rfl

open Kernel.Proofs.Direct.ProcessRun (fieldAddr) in
theorem AtRetryHandler.pollFrontTameX (hw : valid w) (h : AtRetryHandler i sp xs a) (st : Stack sp)
    (nr : procWord i xs.ram 14 = 30)
    (words : ∀ j, j < 22 → saved a (512+8*j) = procWord i xs.ram j)
    (small : (count a).toNat ≤ 32) (data : Direct.UserMap.LayoutWords a.ram)
    (tree : UserState.Tree a.ram i) (back : UserRun.SlotBacked a.ram i) (present : Present a.ram)
    (parked : memLoad a.ram (fieldAddr i 688) 32 = 2)
    (good : Direct.UserCopy.Access.result a.ram false i (buffer a) (bytes a) = 0)
    {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (jrec : ∀ m p v, Direct.UserCopy.Bulk.journal false m i (buffer a) (sp-344) (bytes a).toNat p v →
      J p v)
    (ci : C → i ≠ 0)
    (cp : C → ∀ n, n < (bytes a).toNat →
      ¬ Kernel.Spec.PageTable.privatePage.contains (sp-344 + bump n))
    (kfree : ∀ p, K p → ¬ KStack p) (klow : ∀ p, K p → p.toNat < 2^32)
    (kq : ∀ n, n < (bytes a).toNat → ¬ K (sp-344 + bump n)) :
    ∃ n, HighCert.ATrackC w C K D J n a (AtScan i sp 0x20858a a) := by
  obtain ⟨n2,copy⟩ := Fetch.copyInX hw (x := a) (ret := 0x20858a) st small tree back present
    jrec ci cp kfree klow kq
  refine ⟨(3 + 17) + (n2 + (4 + (2 + initCost a))),?_⟩
  refine (HighCert.ATrackC.ofStack (SCertX.pbacked (AtRetryHandler.pollFetchKX h st nr words small data)) kfree).bind
    fun y fk => ?_
  refine (copy fk.1 fk.2).bind fun z p => ?_
  refine (HighCert.ATrackC.ofStack (Fetch.loadedX
    fk.1 st h.proc small tree good p) kfree).bind fun u l => ?_
  have parked' : memLoad u.ram (fieldAddr i 688) 32 = 2 := by
    rw [st.state l.frame]; exact parked
  exact HighCert.ATrackC.ofStack (l.scanRetryKX st small parked') kfree

open Kernel.Proofs.Direct.ProcessRun (fieldAddr) in
theorem AtRetryHandler.pollFrontAllX (hw : valid w) (h : AtRetryHandler i sp xs a) (st : Stack sp)
    (nr : procWord i xs.ram 14 = 30)
    (words : ∀ j, j < 22 → saved a (512+8*j) = procWord i xs.ram j)
    (small : (count a).toNat ≤ 32) (data : Direct.UserMap.LayoutWords a.ram)
    (tree : UserState.Tree a.ram i) (back : UserRun.SlotBacked a.ram i) (present : Present a.ram)
    (parked : memLoad a.ram (fieldAddr i 688) 32 = 2)
    {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (jrec : ∀ m p v, Direct.UserCopy.Bulk.journal false m i (buffer a) (sp-344) (bytes a).toNat p v →
      J p v)
    (ci : C → i ≠ 0)
    (cp : C → ∀ n, n < (bytes a).toNat →
      ¬ Kernel.Spec.PageTable.privatePage.contains (sp-344 + bump n))
    (kfree : ∀ p, K p → ¬ KStack p) (klow : ∀ p, K p → p.toNat < 2^32)
    (kq : ∀ n, n < (bytes a).toNat → ¬ K (sp-344 + bump n)) :
    ∃ n, HighCert.ATrackC w C K D J n a (fun z =>
      AtScan i sp 0x20858a a z ∨ ReadFault sp 0x20858a a z) := by
  by_cases good : Direct.UserCopy.Access.result a.ram false i (buffer a) (bytes a) = 0
  · obtain ⟨n,run⟩ := AtRetryHandler.pollFrontTameX hw h st nr words small data tree back present parked good
      jrec ci cp kfree klow kq
    exact ⟨n,run.weaken fun _ s => .inl s⟩
  obtain ⟨n2,copy⟩ := Fetch.copyInX hw (x := a) (ret := 0x20858a) st small tree back present
    jrec ci cp kfree klow kq
  refine ⟨(3 + 17) + (n2 + 12),?_⟩
  refine (HighCert.ATrackC.ofStack (SCertX.pbacked (AtRetryHandler.pollFetchKX h st nr
    words small data)) kfree).bind fun y fk => ?_
  refine (copy fk.1 fk.2).bind fun z p => ?_
  have bad : Direct.UserCopy.Access.result y.ram false i (buffer a) (bytes a) ≠ 0 := by
    rw [Direct.UserCopy.Access.result_frame fk.1.req.frame false (buffer a) (bytes a)]
    exact good
  exact (HighCert.ATrackC.ofStack (Fetch.faultX
    fk.1 st (by decide) (refusedPost p bad)) kfree).weaken fun _ f => .inr f

theorem freshFrontAllX (hw : valid w) (st : Stack t) (pc : a.pc = 0x208680) (top : a.regs[4] = t)
    (proc : a.regs[7] = procAddr i) (bufEq : a.regs[6] = buffer a) (cntEq : a.regs[2] = count a)
    (timEq : a.regs[1] = timeout a) (word : memLoad a.ram t 64 = ret) (low : ret.toNat < 2^30)
    (small : (count a).toNat ≤ 32) (data : Direct.UserMap.LayoutWords a.ram)
    (tree : UserState.Tree a.ram i) (back : UserRun.SlotBacked a.ram i) (present : Present a.ram)
    (nz : Direct.NanoTime.mhz a.ram ≠ 0)
    {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (jrec : ∀ m p v, Direct.UserCopy.Bulk.journal false m i (buffer a) (t-344) (bytes a).toNat p v →
      J p v)
    (ci : C → i ≠ 0)
    (cp : C → ∀ n, n < (bytes a).toNat →
      ¬ Kernel.Spec.PageTable.privatePage.contains (t-344 + bump n))
    (kq : ∀ n, n < (bytes a).toNat → ¬ WideKeep (t-344 + bump n)) :
    ∃ n, HighCert.ATrackC w C WideKeep D J n a (fun z =>
      AtScan i t ret a z ∨ ReadFault t ret a z) := by
  have kfree : ∀ p, WideKeep p → ¬ KStack p := fun _ hp => widen_kfree hp
  have klow : ∀ p, WideKeep p → p.toNat < 2^32 := fun _ hp => widen_klow hp
  obtain ⟨n2,copy⟩ := Fetch.copyInX hw (x := a) (ret := ret) st small tree back present
    jrec ci cp kfree klow kq
  have fetch := SCertX.pbacked (freshFetchKX st pc top proc bufEq cntEq timEq word small data)
  by_cases good : Direct.UserCopy.Access.result a.ram false i (buffer a) (bytes a) = 0
  · refine ⟨(3 + 17) + (n2 + (4 + (deadlineCost i a.ram (timeout a) + initCost a))),
      (HighCert.ATrackC.ofStack fetch kfree).bind fun y fk => ?_⟩
    refine (copy fk.1 fk.2).bind fun z p => ?_
    refine (HighCert.ATrackC.ofStack (Fetch.loadedX
      fk.1 st proc small tree good p) kfree).bind
      (k := deadlineCost i a.ram (timeout a) + initCost a) fun u l => ?_
    have nzu : Direct.NanoTime.mhz u.ram ≠ 0 := by rw [st.mhz l.frame]; exact nz
    have tick := set_deadlineTX (w := w) (C := C) (D := D) (J := J) st l.pc l.r14 l.sp nzu
    rw [l.r12,deadlineCost,st.state l.frame] at tick
    unfold deadlineCost
    refine (tick.bind (k := initCost a) fun v clock => ?_).weaken fun _ q => .inl q
    exact HighCert.ATrackC.ofStack ((startKX st clock.pc (l.toReadRegs.keep clock.keep)).pweaken
      fun _ init => l.prepared st small clock init) kfree
  · refine ⟨(3 + 17) + (n2 + 12),(HighCert.ATrackC.ofStack fetch kfree).bind fun y fk => ?_⟩
    refine (copy fk.1 fk.2).bind fun z p => ?_
    have bad : Direct.UserCopy.Access.result y.ram false i (buffer a) (bytes a) ≠ 0 := by
      rw [Direct.UserCopy.Access.result_frame fk.1.req.frame false (buffer a) (bytes a)]
      exact good
    exact (HighCert.ATrackC.ofStack (Fetch.faultX
      fk.1 st low (refusedPost p bad)) kfree).weaken fun _ f => .inr f

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
