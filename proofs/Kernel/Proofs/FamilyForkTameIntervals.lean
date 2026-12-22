import Kernel.Proofs.FamilyForkTameStrong
import Kernel.Proofs.AssemblyTracePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.NetRun (pidCounter)
open Kernel.Proofs.Direct.SlotModel.HighCert (FTrackK ForkTrack KernelResult)
open Kernel.Proofs.Direct.SlotModel.ForkTame (KAlloc KSet KPublish ChildCert)
open Direct.UserImage (journal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure ForkPoint (w : InitialWorld) (e : PlatformEnv) (x : View) (b : PlatformState) : Prop where
  ready : HighCert.Ready w e b
  state : KernelState b
  same : Direct.HighCert.Matches (fun _ => False) x (view b)
  stable : Frame (Resume.StableByte w) x.ram b.cpu.external

abbrev ForkInterval (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p c : Fin 16) (initial n k : Nat) (b : PlatformState) (Q : View → Prop) :=
  Resume.PlanCost e sig (FinishLog w e sig p c initial) n k b
    (fun _ d => KernelResult (fun _ => False) w e b Q d)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {k n m initial : Nat} {b : PlatformState} {x y : View} {pid : BitVec 32}
  {Q R : View → Prop}

theorem bindInterval (first : ForkInterval w e sig p c initial n k b Q)
    (next : ∀ {i d y}, Q y → ForkPoint w e y d → ForkInterval w e sig p c initial m i d R) :
    ForkInterval w e sig p c initial (n+m) k b R := by
  apply Resume.PlanCost.bind first
  rintro i d ⟨ready,state,kept,data,y,post,same,stable⟩
  apply (next (i := i) post ⟨ready,state,same,stable⟩).weaken
  rintro j z ⟨rd,st,kd,dd,last⟩
  exact ⟨rd,st,kept.trans kd,data.trans dd,last⟩

theorem ordinaryInterval (handler : KernelHandler w e sig) (start : ForkPoint w e x b)
    (code : FTrackK w (p ≠ 0) (fun _ => False) (journal c) n x Q) :
    ForkInterval w e sig p c initial n k b Q := by
  have hw := start.ready.world
  have plan := ForkTrack.follow (i := k) code (Direct.UserImage.journal_protects hw c)
    handler start.ready start.state start.same start.stable Direct.HighCert.Policy.none trivial
    (fun q => pauseAvoid q)
  exact (plan.map (Q := FinishLog w e sig p c initial)
    fun _ _ _ _ _ log => finishOrdinary hw initial log).weaken fun out => out.2

theorem incrementInterval (handler : KernelHandler w e sig) (start : ForkPoint w e x b)
    (inc : AtIncrement c pid n Q x) :
    ForkInterval w e sig p c pid.toNat 1 k b (fun y => y.ram = allocatedRam x.ram ∧
      ChildCert c n y (AtPublish c pid Q)) := by
  have hw := start.ready.world
  have track := ForkTrack.ofAvoidGen (w := w) (C := p ≠ 0) (D := fun _ => False)
    (J := journal c) (K := KAlloc) inc.store fun _ u => ForkTame.KAlloc.split u
  have plan := singleStore (i := k) (T := FinishLog w e sig p c pid.toNat) track handler
    start.ready start.state start.same start.stable Direct.HighCert.Policy.none trivial
    (fun log => finishOrdinary hw pid.toNat log)
    (fun log src _ post out => finishIncrement hw inc log src post.1 post.2.1 out)
  apply plan.weaken
  rintro j d ⟨_,rd,st,kd,dd,y,⟨eq,_,setup⟩,same,stable⟩
  exact ⟨rd,st,kd,dd,y,⟨eq,setup⟩,same,stable⟩

theorem setupInterval (handler : KernelHandler w e sig) (start : ForkPoint w e y b)
    (inc : AtIncrement c pid n Q x) (eq : y.ram = allocatedRam x.ram)
    (setup : ChildCert c n y (AtPublish c pid Q)) :
    ForkInterval w e sig p c pid.toNat n k b (fun z => AtPublish c pid Q z ∧
      (memLoad z.ram 0x20d1f4 32).toNat = pid.toNat + 1) := by
  have hw := start.ready.world
  have track := ForkTrack.ofAvoidGen (w := w) (C := p ≠ 0) (D := fun _ => False)
    (J := journal c) (K := KSet c) setup fun _ u => HighCert.KSet.split u
  have plan := track.follow (i := k) (Direct.UserImage.journal_protects hw c)
    handler start.ready start.state start.same start.stable Direct.HighCert.Policy.none trivial
    (fun q u v mem h => pauseAvoid q u v mem h.1)
  obtain ⟨count,free⟩ := incrementRam inc eq start.same.direct
  have last := plan.mapState (Q := FinishLog w e sig p c pid.toNat)
    (H := fun _ a => field a c lm.procStateOff = 0 ∧ pidCounter a = pid.toNat + 1)
    ⟨free,count⟩ (by
      intro t a d o _ log cur
      obtain ⟨step,after,fr⟩ := finishSetup hw pid.toNat log cur.1
      exact ⟨step,after,(heldPid fr).trans cur.2⟩)
  apply last.weaken
  rintro j d ⟨⟨_,rd,st,kd,dd,z,post,same,stable⟩,_,newCount⟩
  exact ⟨rd,st,kd,dd,z,⟨post,(matchedPid same.direct).symm.trans newCount⟩,same,stable⟩

theorem publicationInterval (handler : KernelHandler w e sig) (start : ForkPoint w e x b)
    (h : AtPublish c pid Q x) (count : (memLoad x.ram 0x20d1f4 32).toNat = pid.toNat + 1)
    (parent : Kill.parentWord (publishedView c x).ram c = Kill.pidWord (publishedView c x).ram p) :
    ForkInterval w e sig p c pid.toNat 1 k b (fun y => y = publishedView c x) := by
  have hw := start.ready.world
  have track := ForkTrack.ofAvoidGen (w := w) (C := p ≠ 0) (D := fun _ => False)
    (J := journal c) (K := KPublish c) h.store fun _ u => ForkTame.KPublish.split u
  have plan := singleStore (i := k) (T := FinishLog w e sig p c pid.toNat) track handler
    start.ready start.state start.same start.stable Direct.HighCert.Policy.none trivial
    (fun log => finishOrdinary hw pid.toNat log)
    (fun log src _ eq out => finishPublication hw h count parent log src (eq ▸ out))
  exact plan.weaken fun post => post.2

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
