import Kernel.Proofs.FamilyVectorsPollStageRxCheck
import Kernel.Proofs.FamilyVectorsPollWriteRxCheck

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

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a c : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j l : Nat}
  {t : Addr} {i : Fin 16} {xm z y : View} {r : Addr} {m0 : Ram}

theorem entryPlanX (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (st : Stack t) (small : (count xm).toNat ≤ 32) (on : canNet xm.ram ≠ 0)
    (tables : KernelObjects.FdPipe.FdTables m0) (bal : FsRun.Balanced m0) (ends : FsRun.Ends m0)
    (fr0 : Frame (LowKeep 0) m0 xm.ram) {i : Nat} (hj : i < (count xm).toNat)
    (stg : Stage w e a (LoopAt t ret xm i) l c) :
    ∃ n, Resume.PlanCost e sig (SysTransition.PollTickX w e sig base (pollJ 0)) n l c
      (Stage w e a (LoopAt t ret xm (i+1))) := by
  have safe := pollJ.protects hw 0
  have dma := pollJ.dma 0
  have nic := pollJ.nic hw 0
  refine Stage.casesX (T1 := fun z => (LoopAt t ret xm i z ∧ i < (count xm).toNat) ∧ fdWord t i z.ram ≠ 0x400)
    (T2 := NetAt t ret xm i) stg (fun z q => by
      by_cases isnet : fdWord t i z.ram = 0x400
      · exact Or.inr ⟨⟨q,hj⟩,isnet⟩
      · exact Or.inl ⟨⟨q,hj⟩,isnet⟩) (fun s => ?_) (fun s => ?_)
  · exact Stage.nextX base he hw s safe dma nic fun z _ q _ _ _ =>
      plainCertX st small tables bal ends fr0 q
  obtain ⟨n1,p1⟩ := Stage.nextX (sig := sig) (S := RxReturnedOrTesting t ret xm i) base he hw s safe dma nic fun z _ q _ _ _ =>
    callCertX st small on q
  obtain ⟨n2,p2⟩ := RunGuardCold.Cost.bindVariable (S := Stage w e a (RxReturnedOrTested t ret xm i)) p1 fun st1 =>
    Stage.casesX (base := base)
      (T1 := fun z' => ∃ z z1, NetAt t ret xm i z ∧ NicReadyCall t z z1 ∧
        NetRun.Ready.Returned (t-352) 0x2087b9 z1 z')
      (T2 := fun z' => ∃ z z1, NetAt t ret xm i z ∧ NicReadyCall t z z1 ∧ NetRun.Ready.AtTest (t-352) z1 z')
      st1 (fun z' ⟨z,z1,hn,n1,r⟩ => r.elim (fun r => Or.inl ⟨z,z1,hn,n1,r⟩)
        (fun r => Or.inr ⟨z,z1,hn,n1,r⟩))
      (fun s1 => ⟨0,.here (Stage.mono s1 fun _ ⟨z,z1,hn,n1,r⟩ => ⟨z,z1,hn,n1,Or.inl r⟩)⟩)
      (fun s2 => by
        obtain ⟨n3,p3⟩ := Stage.phaseX (sig := sig) base he hw s2 fun _ ⟨_,_,_,_,at2⟩ => ⟨at2.pc,at2.rcx⟩
        refine ⟨n3,p3.weaken ?_⟩
        rintro _ _ st3
        exact Stage.mono st3 fun z' ⟨z2,⟨z,z1,hn,n1,at2⟩,pc,regs,ram⟩ =>
          ⟨z,z1,hn,n1,Or.inr ⟨z2,at2,pc,regs,ram⟩⟩)
  obtain ⟨n3,p3⟩ := RunGuardCold.Cost.bindVariable (S := Stage w e a (RxReadyReturned t ret xm i)) p2 fun st2 =>
    Stage.nextX base he hw st2 safe dma nic fun _ _ q _ _ _ => retCertX q
  obtain ⟨n4,p4⟩ := RunGuardCold.Cost.bindVariable (S := Stage w e a (LoopAt t ret xm (i+1))) p3
    fun st3 => Stage.nextX base he hw st3 safe dma nic fun _ _ q _ _ _ => txCertX st small q
  exact ⟨_,p4⟩

theorem loopPlanX (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (st : Stack t) (small : (count xm).toNat ≤ 32) (on : canNet xm.ram ≠ 0)
    (tables : KernelObjects.FdPipe.FdTables m0) (bal : FsRun.Balanced m0) (ends : FsRun.Ends m0)
    (fr0 : Frame (LowKeep 0) m0 xm.ram) :
    ∀ r i l c, (count xm).toNat - i = r → i ≤ (count xm).toNat → Stage w e a (LoopAt t ret xm i) l c →
      ∃ n, Resume.PlanCost e sig (SysTransition.PollTickX w e sig base (pollJ 0)) n l c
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
    obtain ⟨n1,p1⟩ := entryPlanX base he hw st small on tables bal ends fr0 hj stg
    obtain ⟨n2,p2⟩ := RunGuardCold.Cost.bindVariable (S := Stage w e a (ScanEnd 0 t ret xm)) p1
      fun st1 => ih (i+1) _ _ (by omega) (by omega) st1
    exact ⟨_,p2⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
