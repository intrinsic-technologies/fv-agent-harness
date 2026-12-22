import Kernel.Proofs.ProcessOutsideForkCopy
import Kernel.Proofs.ProcessOutsideForkPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Fork
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.ProcessRun (allocatedRam publishedView)
open SlotModel.ProcessRun.Family (ForkPoint ForkLog FinishLog finishIncrement
  finishSetup finishPublication incrementRam heldPid matchedPid)
open SlotModel.HighCert (ForkTrack KernelResult)
open SlotModel.ForkTame (ChildN stateWord)
open Direct.UserImage (journal)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.OutsideForkPause.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family (singleStore)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

abbrev Interval (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p c : Fin 16) (initial n k : Nat) (b : PlatformState) (Q : View → Prop) :=
  Cost e sig (FinishLog w e sig p c initial) n k b
    (fun _ d => KernelResult (fun _ => False) w e b Q d)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {k n initial : Nat} {b : PlatformState} {x y : View} {pid : BitVec 32} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem AtPublish.original (h : AtPublish c pid Q x) :
    SlotModel.ProcessRun.AtPublish c pid Q x :=
  ⟨h.pc,h.idx,h.prepared,h.afterStore.mono fun _ u => .inl u,h.result⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem AtIncrement.original (h : AtIncrement c pid n Q x) :
    SlotModel.ProcessRun.AtIncrement c pid n Q x := by
  refine ⟨h.same,h.bound,h.free,?_⟩
  apply (h.store.mono (T := SlotModel.ForkTame.PAlloc) fun _ u => ⟨.inl u.1,u.2⟩).weaken
  rintro z ⟨eq,ax,setup⟩
  exact ⟨eq,ax,(setup.mono (T := SlotModel.ForkTame.PSet c)
    fun _ u => ⟨.inl u.1,u.2⟩).weaken fun _ h => h.original⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem split {A : Addr → Prop} {q : Addr} (h : Tracked q ∧ ¬ A q) :
    (Protected q ∧ ¬ A q) ∨ Window 0x62a9c6 6 q ∨ Window 0x62a9d8 4 q :=
  h.1.imp_left fun u => ⟨u,h.2⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem awayChild (c : Fin 16) {q : Addr} (h : Bytes q) : ¬ ChildN c q := by
  have := h.bounds
  rintro (bad|bad|bad) <;> (try unfold Window at bad) <;> omega

theorem ordinaryInterval (handler : SlotModel.KernelHandler w e sig) (start : ForkPoint w e x b)
    (code : ForkTrack w (p ≠ 0) (fun _ => False) (journal c) Tracked n x Q) :
    Interval w e sig p c initial n k b Q := by
  have hw := start.ready.world
  have plan := ForkTrack.follow (i := k) code (Direct.UserImage.journal_protects hw c)
    handler start.ready start.state start.same start.stable Direct.HighCert.Policy.none trivial
    (fun q => pause q)
  apply Resume.PlanCost.weaken (Resume.PlanCost.map plan (Q := fun t a d o =>
    FinishLog w e sig p c initial t a d o ∧ test e sig t a) fun _ _ _ _ _ log => ordinary hw initial log)
  exact fun out => out.2

theorem incrementInterval (handler : SlotModel.KernelHandler w e sig) (start : ForkPoint w e x b)
    (inc : AtIncrement c pid n Q x) :
    Interval w e sig p c pid.toNat 1 k b (fun y => y.ram = allocatedRam x.ram ∧
      AvoidCert (fun q => Protected q ∧ ¬ ChildN c q) SlotModel.ForkTame.Stamped n y (AtPublish c pid Q)) := by
  have hw := start.ready.world
  have track := ForkTrack.ofAvoidGen (w := w) (C := p ≠ 0) (D := fun _ => False)
    (J := journal c) (K := fun q => Tracked q ∧ ¬ Window 0x20d1f4 4 q)
    inc.store fun _ u => split u
  have plan := singleStore (i := k) (T := fun t a d o =>
      FinishLog w e sig p c pid.toNat t a d o ∧ test e sig t a) track handler
    start.ready start.state start.same start.stable Direct.HighCert.Policy.none trivial
    (fun log => ordinary hw pid.toNat log)
    (fun log src _ post out => ⟨finishIncrement hw inc.original
      (ForkLog.mono log fun _ u => ⟨trackedOld u.1,u.2⟩) src post.1 post.2.1 out,
      logged hw log fun q h => ⟨.inl (.inr h),by have := h.bounds; unfold Window; omega⟩⟩)
  apply plan.weaken
  rintro j d ⟨_,rd,st,kd,dd,z,⟨eq,_,setup⟩,same,stable⟩
  exact ⟨rd,st,kd,dd,z,⟨eq,setup⟩,same,stable⟩

theorem setupInterval (handler : SlotModel.KernelHandler w e sig) (start : ForkPoint w e y b)
    (inc : AtIncrement c pid n Q x) (eq : y.ram = allocatedRam x.ram)
    (setup : AvoidCert (fun q => Protected q ∧ ¬ ChildN c q) SlotModel.ForkTame.Stamped n y
      (AtPublish c pid Q)) :
    Interval w e sig p c pid.toNat n k b (fun z => AtPublish c pid Q z ∧
      (memLoad z.ram 0x20d1f4 32).toNat = pid.toNat + 1) := by
  have hw := start.ready.world
  have track := ForkTrack.ofAvoidGen (w := w) (C := p ≠ 0) (D := fun _ => False)
    (J := journal c) (K := fun q => Tracked q ∧ ¬ ChildN c q) setup fun _ u => split u
  have plan := track.follow (i := k) (Direct.UserImage.journal_protects hw c)
    handler start.ready start.state start.same start.stable Direct.HighCert.Policy.none trivial
    (fun q u v mem h => pause q u v mem h.1)
  obtain ⟨count,free⟩ := incrementRam inc.original eq start.same.direct
  have last := plan.mapState (Q := fun t a d o =>
      FinishLog w e sig p c pid.toNat t a d o ∧ test e sig t a)
    (H := fun _ a => field a c lm.procStateOff = 0 ∧ NetRun.pidCounter a = pid.toNat + 1)
    ⟨free,count⟩ (by
      intro t a d o _ log cur
      obtain ⟨step,after,fr⟩ := finishSetup hw pid.toNat
        (ForkLog.mono log fun _ u => ⟨trackedOld u.1,u.2⟩) cur.1
      exact ⟨⟨step,logged hw log fun _ h => ⟨.inl (.inr h),awayChild c h⟩⟩,after,
        (heldPid fr).trans cur.2⟩)
  apply last.weaken
  rintro j d ⟨⟨_,rd,st,kd,dd,z,post,same,stable⟩,_,newCount⟩
  exact ⟨rd,st,kd,dd,z,⟨post,(matchedPid same.direct).symm.trans newCount⟩,same,stable⟩

theorem publicationInterval (handler : SlotModel.KernelHandler w e sig) (start : ForkPoint w e x b)
    (h : AtPublish c pid Q x) (count : (memLoad x.ram 0x20d1f4 32).toNat = pid.toNat + 1)
    (parent : SlotModel.Kill.parentWord (publishedView c x).ram c =
      SlotModel.Kill.pidWord (publishedView c x).ram p) :
    Interval w e sig p c pid.toNat 1 k b (fun y => y = publishedView c x) := by
  have hw := start.ready.world
  have store := Kernel.Proofs.OutsideFork.Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.store h
  have track := ForkTrack.ofAvoidGen (w := w) (C := p ≠ 0) (D := fun _ => False)
    (J := journal c) (K := fun q => Tracked q ∧ ¬ stateWord c q) store fun _ u => split u
  have plan := singleStore (i := k) (T := fun t a d o =>
      FinishLog w e sig p c pid.toNat t a d o ∧ test e sig t a) track handler
    start.ready start.state start.same start.stable Direct.HighCert.Policy.none trivial
    (fun log => ordinary hw pid.toNat log)
    (fun log src _ eq out => ⟨finishPublication hw h.original count parent
      (ForkLog.mono log fun _ u => ⟨trackedOld u.1,u.2⟩) src (eq ▸ out),
      logged hw log fun q u => ⟨.inl (.inr u),by
        have := u.bounds
        unfold stateWord Window
        omega⟩⟩)
  exact plan.weaken fun post => post.2

end Kernel.Proofs.Direct.ProcessOutside.Fork
