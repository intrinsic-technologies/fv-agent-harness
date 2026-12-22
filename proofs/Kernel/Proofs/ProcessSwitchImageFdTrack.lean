import Kernel.Proofs.ProcessSwitchImageFdStat
import Kernel.Proofs.ProcessSwitchOpen

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.Fd.Pipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
open SlotModel.VisitDescriptor
open SlotModel.VisitDescriptor.Pipe2Physical (Pipe2Seg leafRelease)
open SlotModel.FsRecovery.Close (ReleaseAll ReleaseP)
open NetRun.DenialVisit (Widen Leaf)
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

def Peer (i : Fin 16) (a c : PlatformState) : Prop :=
  ∀ v, v ≠ i → Frame (Region v) a.cpu.external c.cpu.external

def Copy (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k a c o => Pipe2Physical.TameW w e sig b k a c o ∧ Peer i a c

def Tick (i : Fin 16) (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) : Check :=
  fun k a c o => Pipe2Physical.Pipe2Tick U w e sig b k a c o ∧ Peer i a c

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {n l : Nat} {i : Fin 16} {Q : View → Prop}

theorem copyPeer {k : Nat} {a c : PlatformState} {o : StepObs} (hw : valid w)
    (tr : SlotModel.HighCert.TrapSecure (fun _ => False) (SlotModel.UserCopy.Bulk.slotStores true i)
      w e sig k a c o) : Peer i a c := by
  intro v ne
  have avoid : StoresAvoid (c6iMetalLayout.slotRange v).contains e sig k a := by
    intro p x mem hp
    have safe := SlotModel.NanoTime.slot_outside hw v p hp
    exact UserImage.slot_outside ne hp (tr.journal mem safe.2 safe.1.1).2
  obtain ⟨_,ret,cpu⟩ := RunService.cpu_frame tr.replays avoid
  have fr := cpu.trans (device_frame_on tr.edge ret tr.dma (trap_bar tr)
    fun _ hp nic => RunSecurity.nic_outside_slot hw nic v hp)
  rintro p (slot | desc)
  · exact fr p slot
  exact (show UserRun.TableFrame a c from tr.descriptors).fields p desc

theorem track (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (path : ∀ {C : Prop}, (C → i ≠ 0) → SlotModel.HighCert.ATrackS w C
      SlotModel.FsRun.FamilyFiles.VisitStatPath.PhysKeepF (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) n (view h) Q) :
    Resume.PlanCost e sig (Copy i w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) := by
  have code := ATrackS.trapCodeS (e := e) (sig := sig) (path (C := i ≠ 0) id)
  have plan := followCodeXK (I := fun _ _ => True) (i := l) code (SlotModel.Trap.handler (sig := sig) he)
    ready (.inl kc.segments) (.refl _) (.refl _)
    (SlotModel.UserCopy.Bulk.slotStores.protects ready.world true i) Direct.HighCert.Policy.none trivial
    (fun p => TameKcS.pause p fun q hp => by
      rcases hp with hp | hp
      · exact PhysKeep.nmi hp
      · have r : 0x62a9c0 ≤ q.toNat ∧ q.toNat < 0x62a9c0 + 22 := hp
        rw [InterruptFrame.inside]
        omega) kc.cs
  have paired := Pipe2Physical.pairedWeakF b plan hm root hw slotStores_dma (slotStores_nic hw)
  refine (paired.history.map (Q := Copy i w e sig b) fun _ _ _ _ _ hit =>
    ⟨⟨.inr (.inr hit.2.1),i,_,hit.1,hit.2.1,slotStores_dma,slotStores_nic hw,hit.2.2⟩,
      copyPeer hw (CodeCheck.control hit.1).1⟩).weaken ?_
  rintro l2 c2 ⟨body,_,⟨⟨_,res2⟩,kc2⟩⟩
  exact SegEnd.ofTrap kc (body.map fun _ _ _ _ _ hit => .inr (.inr hit.2.1))
    (body.map fun _ _ _ _ _ hit => (CodeCheck.control hit.1).1)
    (RunGuardCold.mxcsrSpan body fun hit => (CodeCheck.check hit.1).1.1.1.2) res2 kc2

theorem stack (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (cert : SlotModel.StackCopy.SCertX n (view h) Q) :
    Resume.PlanCost e sig (Copy i w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) :=
  track (i := i) he hw ready kc hm root fun _ =>
    SlotModel.HighCert.ATrackS.ofStack cert SlotModel.FsRun.FamilyFiles.VisitStatPath.PhysKeepF.kstack

end

section
variable (i : Fin 16) {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {l : Nat} {U : Fin 4 → Prop}

theorem release {k : Nat} {a c : PlatformState} {o : StepObs} {P : Addr → Prop}
    (hw : valid w) (_sub : ∀ p, ReleaseP U p → P p)
    (s : Leaf (fun p => P p ∨ Window 0x62a9c0 22 p) w e sig k a c o)
    (step : Registry.PC.Avoid.Step (ReleaseP U) w e sig k a c o) :
    Tick i U w e sig b k a c o := by
  refine ⟨⟨.inr step,.inl ⟨fun p => P p ∨ Window 0x62a9c0 22 p,fun _ hp => .inr hp,?_⟩⟩,
    fun v _ => dispatch hw (.inr step.1.kernel) v⟩
  first
  | exact s
  | exact ⟨fun p hp => .inl (_sub p hp),s⟩

theorem follow {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : Registry.PC.Avoid.OtherCert (SlotModel.VisitDescriptor.PF.ReleaseP U) n x Q) :
    Resume.PlanCost e sig (Tick i U w e sig b) n l h (fun l2 c =>
      Pipe2Seg U w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := (Registry.PC.Avoid.followOther (sig := sig) (i := l)
    (Widen.input fun _ hp => hp.elim SlotModel.FsRecovery.Close.ReleaseP.input fun w =>
      SlotModel.Workspace.input (.inl ⟨by unfold Window at w; omega,by unfold Window at w; omega⟩))
    (SlotModel.kernelHandler he) rd kc cert mt).history
  refine (plan.map (Q := Tick i U w e sig b)
    fun _ _ _ _ _ s => release i rd.world (fun _ h => h) s (leafRelease s)).weaken ?_
  rintro l2 c ⟨span,_,rd2,kc2,kp2,dk2,_,y,hy,my⟩
  exact ⟨Pipe2Seg.ofLeaf span rd rd2 kc2 kp2 dk2,y,hy,my⟩

theorem followAll {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : Registry.PC.Avoid.OtherCert SlotModel.VisitDescriptor.PF.ReleaseAll n x Q) :
    Resume.PlanCost e sig (Tick i U w e sig b) n l h (fun l2 c =>
      Pipe2Seg U w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := (Registry.PC.Avoid.followOther (sig := sig) (i := l)
    (Widen.input fun _ hp => hp.elim SlotModel.FsRecovery.Close.ReleaseP.input fun w =>
      SlotModel.Workspace.input (.inl ⟨by unfold Window at w; omega,by unfold Window at w; omega⟩))
    (SlotModel.kernelHandler he) rd kc cert mt).history
  refine (plan.map (Q := Tick i U w e sig b)
    fun _ _ _ _ _ s => release i rd.world (fun _ hp => ReleaseAll.of hp) s
      (RunGuardCold.Fresh.pipe2StepAll (leafRelease s))).weaken ?_
  rintro l2 c ⟨span,_,rd2,kc2,kp2,dk2,_,y,hy,my⟩
  have orig := RunGuardCold.Fresh.Pipe2Seg.ofRelease (U := U) (b := b)
    (span.map fun _ _ _ _ _ s => RunGuardCold.Fresh.pipe2StepAll (leafRelease s)) rd rd2 kc2 kp2 dk2
  exact ⟨Pipe2Seg.ofOrig orig (span.map fun _ _ _ _ _ s =>
    (release i rd.world (fun _ hp => ReleaseAll.of hp) s
      (RunGuardCold.Fresh.pipe2StepAll (leafRelease s))).1),y,hy,my⟩

theorem widen {n : Nat} {R : Nat → PlatformState → Prop}
    (plan : Resume.PlanCost e sig (Copy i w e sig b) n l h
      (fun l2 c => SegEnd w e sig b l h l2 c ∧ R l2 c)) :
    Resume.PlanCost e sig (Tick i U w e sig b) n l h
      (fun l2 c => Pipe2Seg U w e sig b l h l2 c ∧ R l2 c) := by
  refine (plan.history.map (Q := Tick i U w e sig b) fun _ _ _ _ _ t =>
    ⟨⟨.inl t.1.1,.inr t.1.2⟩,t.2⟩).weaken ?_
  rintro l2 c ⟨span,_,seg,r⟩
  exact ⟨Pipe2Seg.ofOrig (RunGuardCold.Fresh.Pipe2Seg.ofSeg seg)
    (span.map fun _ _ _ _ _ t => ⟨.inl t.1.1,.inr t.1.2⟩),r⟩

end

end Kernel.Proofs.Direct.ProcessSwitch.Fd.Pipe
