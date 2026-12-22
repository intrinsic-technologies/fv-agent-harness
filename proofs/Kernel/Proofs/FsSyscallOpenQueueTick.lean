import Kernel.Proofs.FamilyPathsSlotSegments
import Kernel.Proofs.FamilyPathsResolveFilter
import Kernel.Proofs.FsSyscallOpenReplied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept TickOf SegEnd)
open Kernel.Proofs.Direct.NetRun.DenialVisit (LeafCert Widen PassiveEffects VisitInvariant)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {k n : Nat} {x : View} {Q : View → Prop} {S : Nat → PlatformState → Prop}

def OpenPhysStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t u v obs => Direct.NetRun.DenialVisit.Leaf HistKept w e sig t u v obs ∨
    Direct.NetRun.DenialVisit.Leaf ReleaseAll w e sig t u v obs ∨
    Resolve.CallTickS w e sig t u v obs

def OpenPhys (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Check :=
  fun t u v obs => OpenPhysStep w e sig t u v obs ∧ RunGuardCold.StrongParkTick w e sig b t u v obs

theorem OpenPhys.check {t : Nat} {u v : PlatformState} {obs : StepObs}
    (h : OpenPhys w e sig b t u v obs) :
    Assembly.Slice.StrongTick w e sig b t u v obs ∧ RunService.GuardedCpu w e sig t u v obs :=
  ⟨h.2.strong,h.2.1.2.2.2.2.1⟩

theorem OpenPhys.effects {t : Nat} (hb : Booted pin w e b)
    (edge : Edge e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t))
    (hit : OpenPhys w e sig b t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t)) :
    PassiveEffects VisitInvariant w e sig b t := by
  rcases hit.1 with hist | rel | call
  · exact NetRun.DenialVisit.Leaf.visitEffects hb edge hist
  · exact NetRun.DenialVisit.Leaf.visitEffects hb edge rel
  · exact Resolve.CallTickS.effects hb edge call hit.2.1

theorem followReleaseP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external)
    (proof : LeafCert ReleaseAll n x Q) (mt : Matches x (view a)) :
    Resume.PlanCost e sig (OpenPhys w e sig b) n k a (fun l c =>
      SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧ ∃ z, Q z ∧ Matches z (view c)) := by
  have hw := rd.world
  have path := Registry.PC.Avoid.followOther (i := k) release_input handler rd kc proof mt
  refine (path.history.map (Q := OpenPhys w e sig b) ?_).weaken ?_
  · intro t u v obs _ hit
    exact ⟨.inr (.inl hit),leafPark hw hit⟩
  · rintro l c ⟨span,_,post,seg,keep,data,_,result⟩
    refine ⟨segOfLeaves hw span rd post seg keep data,?_,result⟩
    exact span.fold (fun _ d => restricted w d.cpu.external) hm
      fun _ _ _ _ old _ hit => old.frame (hit.1.1.kernel.run.frame.mono fun _ hp => .inr (.inr hp))

theorem relStepRP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches x (view a))
    (cert : LeafCert ReleaseAll n x Q)
    (next : ∀ l c y, SegEnd w e sig b k a l c → restricted w c.cpu.external → Q y →
      Matches y (view c) → ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m l c S) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m k a S := by
  have path := followReleaseP handler rd kc hm cert mt (k := k) (b := b)
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable path (S := S) (by
    rintro l c ⟨seg,hc,y,q,rel⟩
    exact next l c y seg hc q rel)
  exact ⟨n+m,total⟩

theorem relStepP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (cert : LeafCert ReleaseAll n x Q)
    (next : ∀ l c y, SegEnd w e sig b k a l c → Q y → Matches y (view c) →
      ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m l c S) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m k a S := by
  have path := Registry.PC.Avoid.followOther (i := k) release_input handler rd kc cert mt
  have hw := rd.world
  have pl : Resume.PlanCost e sig (OpenPhys w e sig b) n k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
    refine (path.history.map (Q := OpenPhys w e sig b) ?_).weaken ?_
    · intro t u v obs _ hit
      exact ⟨.inr (.inl hit),leafPark hw hit⟩
    · rintro l c ⟨span,_,post,seg,keep,data,_,result⟩
      exact ⟨segOfLeaves hw span rd post seg keep data,result⟩
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable pl (S := S) (by
    rintro l c ⟨seg,y,q,rel⟩
    exact next l c y seg q rel)
  exact ⟨n+m,total⟩

theorem extendP {l : Nat} {c : PlatformState} {R : Nat → PlatformState → Prop}
    (seg : SegEnd w e sig b k a l c)
    (h : ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m l c (fun l' c' =>
      SegEnd w e sig b l c l' c' ∧ R l' c')) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m l c (fun l' c' =>
      SegEnd w e sig b k a l' c' ∧ R l' c') := by
  obtain ⟨m,pl⟩ := h
  exact ⟨m,pl.weaken fun ⟨s,r⟩ => ⟨seg.trans s,r⟩⟩

theorem followLeafP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a)
    (proof : SysTransition.Driver.Framed.Safe.Proof n (view a) Q) :
    Resume.PlanCost e sig (OpenPhys w e sig b) n k a (fun l c =>
      Span e sig (SlotModel.KernelChecked w e sig) k a l c ∧ SegEnd w e sig b k a l c ∧
      ∃ z, Q z ∧ Matches z (view c)) := by
  have path := Registry.PC.Avoid.followOther (i := k)
    (Widen.input SysTransition.History.protectedInput) handler rd kc (FamilyFiles.fileLeaf proof)
    (.refl _)
  refine (path.history.map (Q := OpenPhys w e sig b) ?_).weaken ?_
  · intro t u v obs _ hit
    have tick : RunGuardCold.Fresh.Tick w e sig b t u v obs :=
      .inr (.inl (FamilyFiles.leafHistory hit))
    exact ⟨.inl hit,tick.park rd.world,tick.strong.2⟩
  · rintro l c ⟨span,_,post,seg,keep,data,_,result⟩
    have hist := span.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
      fun _ _ _ _ _ hit => FamilyFiles.leafHistory hit
    exact ⟨hist.map fun _ _ _ _ _ hit => hit.1.kernel,
      SegEnd.ofHistory hist rd post seg keep data,result⟩

theorem resolveTypedP (hw : valid w) (hm : restricted w a.cpu.external)
    {R : Resume.Post} (path : Resume.PlanCost e sig (Resolve.CallTickS w e sig) n k a R) :
    Resume.PlanCost e sig (OpenPhys w e sig b) n k a R := by
  have keep := SysTransition.costCarry (H := fun _ z => restricted w z.cpu.external)
    (X := RunGuardCold.Fresh.Tick w e sig b) path hm (by
      intro t u v o _ hit old
      rcases Resolve.CallTickX.original (Resolve.CallTickS.toX hit) with copy | walk
      · exact ⟨FamilyFiles.copyFreshTick b hw copy old,copy.1.1.retain old⟩
      · exact ⟨FamilyFiles.walkFreshTick b hw walk,
          old.frame (walk.1.kernel.run.frame.mono fun _ hp => .inr (.inr hp))⟩)
  exact (keep.map (Q := OpenPhys w e sig b) fun _ _ _ _ _ hit =>
    ⟨.inr (.inr hit.1),hit.2.park hw,hit.2.strong.2⟩).weaken fun h => h.1

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
