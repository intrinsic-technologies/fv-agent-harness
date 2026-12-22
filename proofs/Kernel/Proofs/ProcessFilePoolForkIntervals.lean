import Kernel.Proofs.ProcessFilePoolForkFollow
import Kernel.Proofs.ProcessFilePoolForkIncrement
import Kernel.Proofs.ProcessFilePoolIdentity
import Kernel.Proofs.ProcessOutsideForkIntervals

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Fork.Pool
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
open SlotModel.HighCert.PoolFork (KeepsFile)
open Direct.ProcessFilePool (Headers Slots IdentityByte)
local notation "Allocation" => Kernel.Proofs.Direct.SlotModel.ProcessRun.PoolFork.AtIncrement
local notation "Setup" => Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1100000

def Fixed (a d : PlatformState) := Frame Headers a.cpu.external d.cpu.external

abbrev Stage (R : PlatformState → PlatformState → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p c : Fin 16) (initial n k : Nat) (b : PlatformState) (Q : View → Prop) :=
  Resume.PlanCost e sig
    (fun t a d o => FinishLog w e sig p c initial t a d o ∧ test e sig t a ∧ R a d) n k b
    (fun _ d => KernelResult (fun _ => False) w e b Q d)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {k n initial : Nat} {b a d : PlatformState} {o : StepObs} {x y : View}
  {pid : BitVec 32} {Q : View → Prop} {K : Addr → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem bounds {q : Addr} (hit : Headers q) : 0x20d210 ≤ q.toNat ∧ q.toNat < 0x212960 := by
  unfold Headers Slots Window at hit
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem tracked {q : Addr} (hit : Headers q) : Tracked q :=
  .inl (.inl (.inl (.inr (Headers.files hit))))

omit [Kernel.Proofs.NetworkConfig] in
theorem keep (edge : Edge e sig k a d o) (keptBytes : test e sig k a) (fr : Fixed a d) : KeepsFile a d := by
  have full : Frame IdentityByte a.cpu.external d.cpu.external := by
    intro q hp
    rcases hp with ⟨i,hi,lo,top⟩ | ⟨j,lo,top⟩ | slot
    · exact keptBytes d o edge q ⟨i,hi,lo,by omega,.inl (by omega)⟩
    · have := j.isLt
      exact fr q (.inr ⟨by omega,by omega⟩)
    exact fr q (.inl slot)
  intro fd o u held
  exact IdentityByte.file full held

theorem fixedLog (hw : valid w) (log : ForkLog K w e sig p c k a d o)
    (sub : ∀ q, Headers q → K q) : Fixed a d := by
  have avoid : SlotModel.SysTransition.StoresAvoid Headers e sig k a :=
    fun q v mem hit => log.1.2.1.2 q v mem (sub q hit)
  obtain ⟨m,ret,fr⟩ := RunService.cpu_frame log.1.1.replays avoid
  refine (fr.trans (device_frame_on log.1.1.edge ret log.1.1.trace.dma
    (SlotModel.SysTransition.trace_bar log.1.1.trace) fun q hit => ?_))
  have := bounds hit
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ q.toNat ∧ q.toNat < 0xa8002000))
  omega

theorem baseLog (hw : valid w) (initial : Nat) (log : ForkLog Tracked w e sig p c k a d o) :
    FinishLog w e sig p c initial k a d o ∧ test e sig k a ∧ Fixed a d :=
  ⟨(ordinary hw initial log).1,(ordinary hw initial log).2,fixedLog hw log fun _ h => tracked h⟩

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
    Stage Fixed w e sig p c initial n k b Q := by
  have hw := start.ready.world
  have plan := ForkTrack.follow (i := k) code (Direct.UserImage.journal_protects hw c)
    handler start.ready start.state start.same start.stable Direct.HighCert.Policy.none trivial
    (fun q => pause q)
  apply Resume.PlanCost.weaken (Resume.PlanCost.map plan (Q := fun t a d o =>
    FinishLog w e sig p c initial t a d o ∧ test e sig t a ∧ Fixed a d) fun _ _ _ _ _ log => baseLog hw initial log)
  exact fun out => out.2

theorem incrementInterval (handler : SlotModel.KernelHandler w e sig) (start : ForkPoint w e x b)
    (inc : Allocation c pid n Q x) :
    Stage Fixed w e sig p c pid.toNat 1 k b (fun y => y.ram = allocatedRam x.ram ∧
      Setup c n y (AtPublish c pid Q)) := by
  have hw := start.ready.world
  have track := ForkTrack.ofAvoidGen (w := w) (C := p ≠ 0) (D := fun _ => False)
    (J := journal c) (K := fun q => Tracked q ∧ ¬ Window 0x20d1f4 4 q)
    inc.store fun _ u => split u
  have plan := singleStore (i := k) (T := fun t a d o =>
      FinishLog w e sig p c pid.toNat t a d o ∧ test e sig t a ∧ Fixed a d) track handler
    start.ready start.state start.same start.stable Direct.HighCert.Policy.none trivial
    (fun log => baseLog hw pid.toNat log)
    (fun log src _ post out => ⟨finishIncrement hw inc.original.original
      (ForkLog.mono log fun _ u => ⟨trackedOld u.1,u.2⟩) src post.1 post.2.1 out,
      (logged hw log fun q h => ⟨.inl (.inr h),by have := h.bounds; unfold Window; omega⟩),
      fixedLog hw log fun q h => ⟨tracked h,by have := bounds h; unfold Window; omega⟩⟩)
  apply plan.weaken
  rintro j d ⟨_,rd,st,kd,dd,z,⟨eq,_,setup⟩,same,stable⟩
  exact ⟨rd,st,kd,dd,z,⟨eq,setup⟩,same,stable⟩

theorem setupInterval (handler : SlotModel.KernelHandler w e sig) (start : ForkPoint w e y b)
    (inc : Allocation c pid n Q x) (eq : y.ram = allocatedRam x.ram)
    (setup : Setup c n y (AtPublish c pid Q)) (peer : c ≠ 1)
    (room : Direct.ProcessFilePool.Fork.Room b.cpu.external n) :
    Stage KeepsFile w e sig p c pid.toNat n k b (fun z => AtPublish c pid Q z ∧
      (memLoad z.ram 0x20d1f4 32).toNat = pid.toNat + 1) := by
  have hw := start.ready.world
  have plan := SlotModel.HighCert.PoolFork.follow (i := k) (w := w) (C := p ≠ 0) (D := fun _ => False)
    (J := journal c) (K := fun q => Tracked q ∧ ¬ ChildN c q) setup peer room
    (fun _ u => split u) (Direct.UserImage.journal_protects hw c)
    handler start.ready start.state start.same start.stable Direct.HighCert.Policy.none trivial
    (fun q u v mem h => pause q u v mem h.1)
  obtain ⟨count,free⟩ := incrementRam inc.original.original eq start.same.direct
  have last := plan.mapState (Q := fun t a d o =>
      FinishLog w e sig p c pid.toNat t a d o ∧ test e sig t a ∧ KeepsFile a d)
    (H := fun _ a => field a c lm.procStateOff = 0 ∧ NetRun.pidCounter a = pid.toNat + 1)
    ⟨free,count⟩ (by
      rintro t a d o _ ⟨log,keep⟩ cur
      obtain ⟨step,after,fr⟩ := finishSetup hw pid.toNat
        (ForkLog.mono log fun _ u => ⟨trackedOld u.1,u.2⟩) cur.1
      exact ⟨⟨step,(logged hw log fun _ h => ⟨.inl (.inr h),awayChild c h⟩),keep⟩,after,
        (heldPid fr).trans cur.2⟩)
  apply last.weaken
  rintro j d ⟨⟨_,rd,st,kd,dd,z,post,same,stable⟩,_,newCount⟩
  exact ⟨rd,st,kd,dd,z,⟨post,(matchedPid same.direct).symm.trans newCount⟩,same,stable⟩

theorem publicationInterval (handler : SlotModel.KernelHandler w e sig) (start : ForkPoint w e x b)
    (h : AtPublish c pid Q x) (count : (memLoad x.ram 0x20d1f4 32).toNat = pid.toNat + 1)
    (parent : SlotModel.Kill.parentWord (publishedView c x).ram c =
      SlotModel.Kill.pidWord (publishedView c x).ram p) :
    Stage Fixed w e sig p c pid.toNat 1 k b (fun y => y = publishedView c x) := by
  have hw := start.ready.world
  have store := Kernel.Proofs.OutsideFork.Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.store h
  have track := ForkTrack.ofAvoidGen (w := w) (C := p ≠ 0) (D := fun _ => False)
    (J := journal c) (K := fun q => Tracked q ∧ ¬ stateWord c q) store fun _ u => split u
  have plan := singleStore (i := k) (T := fun t a d o =>
      FinishLog w e sig p c pid.toNat t a d o ∧ test e sig t a ∧ Fixed a d) track handler
    start.ready start.state start.same start.stable Direct.HighCert.Policy.none trivial
    (fun log => baseLog hw pid.toNat log)
    (fun log src _ eq out => ⟨finishPublication hw h.original count parent
      (ForkLog.mono log fun _ u => ⟨trackedOld u.1,u.2⟩) src (eq ▸ out),
      (logged hw log fun q u => ⟨.inl (.inr u),by
        have := u.bounds
        unfold stateWord Window
        omega⟩),
      fixedLog hw log fun q u => ⟨tracked u,by
        have := c.isLt
        unfold Headers Slots Window at u
        unfold stateWord Window
        omega⟩⟩)
  exact plan.weaken fun post => post.2

end Kernel.Proofs.Direct.ProcessOutside.Fork.Pool
