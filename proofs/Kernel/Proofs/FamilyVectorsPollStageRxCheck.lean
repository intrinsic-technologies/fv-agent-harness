import Kernel.Proofs.FamilyVectorsPollTypedRxCheck
import Kernel.Proofs.FamilyVectorsPollZero
import Kernel.Proofs.FamilyVectorsPollNicSteps

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
open Kernel.Proofs.Direct.SlotModel.SysTransition (procWord ParkKeep WideKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a c : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j l : Nat}

theorem Stage.nextX {R S : View → Prop} {J : Addr → UInt8 → Prop}
    (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (st : Stage w e a R l c) (safe : Direct.HighCert.Protects w J)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p) (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (cert : ∀ z y, R z → Direct.HighCert.Shadow w z y →
      HighCert.Matches (fun _ => False) y (view c) → SysTransition.Through w e a c →
      ∃ n, HighCert.ATrackC w True WideKeep (fun _ => False) J n z S) :
    ∃ n, Resume.PlanCost e sig (SysTransition.PollTickX w e sig base J) n l c (Stage w e a S) := by
  obtain ⟨d,thr,mx1,res,hm,kc,mx2⟩ := st
  have thr' := thr.extend res hm
  obtain ⟨n,plan⟩ := SysTransition.segmentNextTypedXK (k := l) base he hw res hm kc safe dma nic
    fun z y q sh same => cert z y q sh same thr'
  refine ⟨n,plan.weaken ?_⟩
  rintro l' f ⟨⟨sp,_,⟨⟨_,res'⟩,kc'⟩⟩,hm'⟩
  exact ⟨c,thr',fun v => mx2 (mx1 v),res',hm',kc',
    Trap.MxKeeps.along sp (fun hit => (SysTransition.CodeCheck.check hit).1.1.2)⟩

theorem Stage.next0X {R S : View → Prop} {J : Addr → UInt8 → Prop}
    (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (st : Stage w e a R l c)
    (root : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some v → v = 0)
    (safe : Direct.HighCert.Protects w J)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p) (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (cert : ∀ z y, R z → Direct.HighCert.Shadow w z y →
      HighCert.Matches (fun _ => False) y (view c) → SysTransition.Through w e a c →
      ∃ n, HighCert.ATrackC w False WideKeep (fun _ => False) J n z S) :
    ∃ n, Resume.PlanCost e sig (SysTransition.PollTickX w e sig base J) n l c (Stage w e a S) := by
  obtain ⟨d,thr,mx1,res,hm,kc,mx2⟩ := st
  have thr' := thr.extend res hm
  have rc : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 c.cpu.CR3 = some v → v = 0 := by
    intro v act
    rw [thr'.kept.root] at act
    exact root v act
  obtain ⟨n,plan⟩ := SysTransition.segmentNextTypedXK0 (k := l) base he hw res hm kc rc safe dma nic
    fun z y q sh same => cert z y q sh same thr'
  refine ⟨n,plan.weaken ?_⟩
  rintro l' f ⟨⟨sp,_,⟨⟨_,res'⟩,kc'⟩⟩,hm',_⟩
  exact ⟨c,thr',fun v => mx2 (mx1 v),res',hm',kc',
    Trap.MxKeeps.along sp (fun hit => (SysTransition.CodeCheck.check hit).1.2)⟩

theorem Stage.casesX {base : PlatformState} {J : Addr → UInt8 → Prop} {R S T1 T2 : View → Prop}
    (st : Stage w e a R l c) (h : ∀ z, R z → T1 z ∨ T2 z)
    (k1 : Stage w e a T1 l c →
      ∃ n, Resume.PlanCost e sig (SysTransition.PollTickX w e sig base J) n l c (Stage w e a S))
    (k2 : Stage w e a T2 l c →
      ∃ n, Resume.PlanCost e sig (SysTransition.PollTickX w e sig base J) n l c (Stage w e a S)) :
    ∃ n, Resume.PlanCost e sig (SysTransition.PollTickX w e sig base J) n l c (Stage w e a S) := by
  obtain ⟨d,thr,mx1,res,hm,kc,mx2⟩ := st
  obtain ⟨r1,r2,r3,r4,r5,r6,y,⟨z,hz,sh⟩,same,fr⟩ := res
  rcases h z hz with s | t'
  · exact k1 ⟨d,thr,mx1,⟨r1,r2,r3,r4,r5,r6,y,⟨z,s,sh⟩,same,fr⟩,hm,kc,mx2⟩
  · exact k2 ⟨d,thr,mx1,⟨r1,r2,r3,r4,r5,r6,y,⟨z,t',sh⟩,same,fr⟩,hm,kc,mx2⟩

theorem Stage.phaseX {R : View → Prop} {J : Addr → UInt8 → Prop} (base : PlatformState) (he : EnvValid c6iMetalLayout e)
    (hw : valid w) (st : Stage w e a R l c)
    (h : ∀ z, R z → z.pc = 0x2096b2 ∧ ∃ hh, z.regs[1] = NetRun.Rx.index hh) :
    ∃ n, Resume.PlanCost e sig (SysTransition.PollTickX w e sig base J) n l c
      (Stage w e a (fun z' => ∃ z, R z ∧ z'.pc = 0x2096bc ∧ z'.regs = z.regs ∧ z'.ram = z.ram)) := by
  obtain ⟨d,thr,mx1,res,hm,kc,mx2⟩ := st
  have thr' := thr.extend res hm
  obtain ⟨ready,seg,_,_,_,_,y,⟨z,hz,sh⟩,same,fr⟩ := res
  obtain ⟨zpc,hh,rcx⟩ := h z hz
  have ypc : y.pc = 0x2096b2 := sh.pc.trans zpc
  have yrcx : ∃ hh, y.regs[1] = NetRun.Rx.index hh := ⟨hh,by rw [sh.regs]; exact rcx⟩
  have plan := SysTransition.phaseTypedX (sig := sig) (J := J) (k := l) base he hw ready seg ypc yrcx same fr
    hm kc
  refine ⟨1,plan.weaken ?_⟩
  rintro l' f ⟨res',hm',kc',mx'⟩
  refine ⟨c,thr',fun v => mx2 (mx1 v),?_,hm',kc',mx'⟩
  obtain ⟨r1,r2,r3,r4,r5,r6,y',⟨p1,p2,p3⟩,same',fr'⟩ := res'
  have m' := Direct.HighCert.Shadow.masked w y'
  refine ⟨r1,r2,r3,r4,r5,r6,y',⟨Direct.HighCert.mask w y',⟨z,hz,?_,?_,?_⟩,m'⟩,same',fr'⟩
  · exact m'.pc.symm.trans p1
  · exact m'.regs.symm.trans (p2.trans sh.regs)
  · rw [← SysTransition.shadow_mask sh]
    exact mask_ram_eq p3

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
