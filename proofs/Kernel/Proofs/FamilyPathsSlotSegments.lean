import Kernel.Proofs.FamilyPathsVisitTicks
import Kernel.Proofs.RunGuardFreshEndAt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen PassiveEffects VisitInvariant)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {base a c : PlatformState} {k n l : Nat} {x : View} {Q : View → Prop} {R : Resume.Post}

def BodyTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun t x y o =>
  Resolve.CallTickS w e sig t x y o ∧ RunGuardCold.StrongParkTick w e sig b t x y o

theorem BodyTick.check {o : StepObs} (hit : BodyTick w e sig base k a c o) :
    Assembly.Slice.StrongTick w e sig base k a c o ∧ RunService.GuardedCpu w e sig k a c o :=
  ⟨hit.2.strong,hit.2.1.2.2.2.2.1⟩

theorem BodyTick.effects (hb : Booted pin w e base)
    (edge : Edge e sig k (traceWith e sig base k) (traceWith e sig base (k+1))
      (obsWith e sig base k))
    (hit : BodyTick w e sig base k (traceWith e sig base k) (traceWith e sig base (k+1))
      (obsWith e sig base k)) :
    PassiveEffects VisitInvariant w e sig base k :=
  Resolve.CallTickS.effects hb edge hit.1 hit.2.1

theorem pathWalkS (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (ks : KernelState a) (hm : restricted w a.cpu.external)
    (mt : Matches x (view a)) (cert : Registry.PC.PhysicalJournal.Cert n x Q) :
    Resume.PlanCost e sig (Resolve.CallTickS w e sig) n k a (fun j b =>
      Span e sig (KernelChecked w e sig) k a j b ∧ SegEnd w e sig base k a j b ∧
      restricted w b.cpu.external ∧ ∃ y, Q y ∧ Matches y (view b)) := by
  have path := Registry.PC.Avoid.followOther (i := k) (P := Widen Registry.PC.Journal.kept)
    (Widen.input fun _ => Registry.PC.Journal.kept_input) handler rd ks cert mt
  refine (path.history.map (Q := Resolve.CallTickS w e sig) fun _ _ _ _ _ hit =>
    Or.inr hit).weaken ?_
  rintro j b ⟨span,_,post,kernel,keep,data,mx,out⟩
  have walk := span.map (Q := Resolve.WalkTick w e sig) fun _ _ _ _ _ hit => Resolve.walkKept hit
  have steps := walk.map (Q := KernelChecked w e sig) fun _ _ _ _ _ hit => hit.1.kernel
  have ticks := walk.map (Q := RunGuardCold.Fresh.Tick w e sig base)
    fun _ _ _ _ _ hit => FamilyFiles.walkFreshTick base rd.world hit
  have back : Direct.HighCert.Backing a.cpu.external b.cpu.external :=
    steps.fold (fun _ z => Direct.HighCert.Backing a.cpu.external z.cpu.external) (fun _ hp => hp)
      fun _ _ _ _ prev edge hit p hp => HighCert.replayPresent edge hit.replays p (prev p hp)
  exact ⟨steps,⟨ticks,post,kernel,keep,data,back,UserRun.TableFrame.block steps,
    fun old => KernelChecked.memory steps rd post keep old,fun old => old.block steps,
    fun v => by rw [mx]; exact v⟩,Resolve.walkRestricted walk hm,out⟩

theorem pathCopyS (base : PlatformState) (hw : valid w) (hm : restricted w a.cpu.external)
    (path : Resume.PlanCost e sig (Resolve.CopyTickS w e sig) n k a
      (fun _ => HighCert.KernelResult (fun _ => False) w e a Q)) :
    Resume.PlanCost e sig (Resolve.CallTickS w e sig) n k a (fun j b =>
      SegEnd w e sig base k a j b ∧ restricted w b.cpu.external ∧
      ∃ y, Q y ∧ Matches y (view b)) := by
  refine (path.history.map (Q := Resolve.CallTickS w e sig) fun _ _ _ _ _ hit =>
    Or.inl hit).weaken ?_
  rintro j b ⟨span,_,rd,ks,keep,data,y,post,rel,_⟩
  have copy := span.map (Q := Resolve.CopyTick w e sig)
    fun _ _ _ _ _ hit => Resolve.copyKept hit.1.1
  have trace := copy.map (Q := HighCert.KernelTrace (fun _ => False) (fun _ _ => False) w e sig)
    fun _ _ _ _ _ hit => hit.1.1
  have tables := HighCert.KernelTrace.tables trace
  have back : Direct.HighCert.Backing a.cpu.external b.cpu.external :=
    trace.fold (fun _ z => Direct.HighCert.Backing a.cpu.external z.cpu.external) (fun _ hp => hp)
      fun _ _ _ _ prev _ hit p hp => hit.trace.present (prev p hp)
  have hb := copy.fold (fun _ d => restricted w d.cpu.external) hm
    fun _ _ _ _ prev _ hit => hit.1.1.retain prev
  refine ⟨⟨FamilyFiles.resolveTicks base hw hm copy (.zero _ _),rd.toReady,ks,keep,data,
    back,tables,?_,?_,?_⟩,hb,y,post,rel.direct⟩
  · intro old
    exact ⟨old.holes.slot keep.tables,old.installed.frame tables.fields,
      fun p hp => back p (old.trap p hp),fun p hp => back p (old.nmi p hp),
      fun t p hp => back p (old.slots t p hp)⟩
  · intro old
    exact trace.fold (UserRun.Prior sig) old fun _ _ _ _ _ _ hit => hit.prior
  · exact fun old => Trap.MxKeeps.along copy (fun hit => hit.1.2.2.2) old

theorem pathTypedS (base : PlatformState) (hw : valid w) (hm : restricted w a.cpu.external)
    (path : Resume.PlanCost e sig (Resolve.CallTickS w e sig) n k a R) :
    Resume.PlanCost e sig (BodyTick w e sig base) n k a R := by
  have keep := SysTransition.costCarry (H := fun _ z => restricted w z.cpu.external)
    (X := RunGuardCold.Fresh.Tick w e sig base) path hm (by
      intro t u v o _ hit old
      rcases Resolve.CallTickX.original (Resolve.CallTickS.toX hit) with copy | walk
      · exact ⟨FamilyFiles.copyFreshTick base hw copy old,copy.1.1.retain old⟩
      · exact ⟨FamilyFiles.walkFreshTick base hw walk,
          old.frame (walk.1.kernel.run.frame.mono fun _ hp => .inr (.inr hp))⟩)
  exact (keep.map (Q := BodyTick w e sig base) fun _ _ _ _ _ hit =>
    ⟨hit.1,hit.2.park hw,hit.2.strong.2⟩).weaken fun h => h.1

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
