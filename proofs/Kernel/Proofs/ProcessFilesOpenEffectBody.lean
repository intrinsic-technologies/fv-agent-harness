import Kernel.Proofs.ProcessFilesOpenEffectSplit

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoId inodeAddr_bounds)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records poolWords)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {k : Nat} {x y y0 z u v : View} {i d : Nat} {p : Fin 16} {m : Ram} {rs : Direct.ProcessRun.Regs}

def Returned (rs : Direct.ProcessRun.Regs) (p : Fin 16) (z v : View) : Prop :=
  Signed.HeadExit rs z v ∨
    ∃ y u i, ∃ d : Fin 32, AtSplit rs p z y ∧ (rs[2].setWidth 32 &&& 3#32) ≠ 3#32 ∧
      i < 256 ∧
      ((memLoad y.ram 0x123fee4 32 = BitVec.ofNat 32 i ∧ Existing p i y u) ∨
        (memLoad y.ram 0x123fee4 32 = 0xffffffff ∧ Creation p i y u)) ∧
      Open.Mode.Outcome rs u poolWords i p d v

theorem Returned.pc (h : Returned rs p z v) : v.pc = 0x200cae := by
  rcases h with early | ⟨_,_,_,_,_,_,_,_,out⟩
  · exact early.pc
  exact out.result.pc

variable [Kernel.Proofs.NetworkConfig]

theorem bodyPlanP (handler : KernelHandler w e sig) (hrd : HighCert.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches z (view a))
    (res : OpenResolved rs m z) (proc : rs[7] = Direct.ProcessRun.entryAddr p)
    (bad : z.regs[0] ≠ 0 → z.regs[0].msb = true) (rt : RuntimeTables w z.ram)
    (uid : memLoad z.ram (Direct.ProcessRun.entryAddr p + 700) 32 ≠ 0) :
    ∃ cost, Resume.PlanCost e sig (OpenPhys w e sig b) cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ v, Returned rs p z v ∧
        Matches v (view c)) := by
  obtain ⟨n0,cert⟩ := Signed.headA res bad proc
  refine relStepRP (b := b) handler hrd.toReady kc hm mt cert ?_
  rintro l c y seg hc out rel
  rcases out with hx | ⟨hs,acc⟩
  · exact ⟨0,.here ⟨seg,y,.inl hx,rel⟩⟩
  apply extendP seg
  obtain ⟨c1,pl⟩ := splitPlanP (b := b) (k := l) handler (Paths.pathHighReady hrd seg) seg.kernel hc
    rel res hs proc
  obtain ⟨c2,total⟩ := RunGuardCold.Cost.bindVariable pl
    (S := fun l' c' => SegEnd w e sig b l c l' c' ∧ ∃ v, Returned rs p z v ∧ Matches v (view c'))
    (by
    rintro l2 c2 ⟨s2,u,out,um⟩
    rcases out with hx | ⟨i,hi,ino,tl⟩ | ⟨miss,i,made⟩
    · exact ⟨0,.here ⟨s2,u,.inl hx,um⟩⟩
    · apply extendP s2
      obtain ⟨d,_,cert⟩ := existingSelected rt res hs proc tl.tail hi ino uid
      refine relStepP (b := b) handler s2.ready s2.kernel um cert ?_
      rintro l3 c3 v s3 ⟨out,_,_⟩ vm
      exact ⟨0,.here ⟨s3,v,.inr ⟨y,u,i,d,hs,acc,hi,.inl ⟨ino,tl⟩,out⟩,vm⟩⟩
    · apply extendP s2
      obtain ⟨d,_,cert⟩ := selectedCreation rt res hs proc made
      refine relStepP (b := b) handler s2.ready s2.kernel um cert ?_
      rintro l3 c3 v s3 ⟨out,_,_⟩ vm
      exact ⟨0,.here ⟨s3,v,.inr ⟨y,u,i,d,hs,acc,made.bound,.inr ⟨miss,made⟩,out⟩,vm⟩⟩)
  exact ⟨c1+c2,total⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
