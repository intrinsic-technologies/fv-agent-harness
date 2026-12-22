import Kernel.Proofs.VisitDescriptorPipe2PhysicalTame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.PipeEffects.FdRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit
set_option autoImplicit false

theorem filterFrame {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
    {a c : PlatformState} {o : StepObs} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (hw : valid w) (step : HighCert.TrapSecure D J w e sig k a c o)
    (avoid : StoresAvoid FsRun.FamilyFiles.VisitStatPath.FilterBytes e sig k a) :
    Frame FsRun.FamilyFiles.VisitStatPath.FilterBytes a.cpu.external c.cpu.external := by
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
  refine fr.trans (device_frame_on step.edge ret step.dma (trap_bar step) ?_)
  intro p hp
  have r : 0x62a9c0 ≤ p.toNat ∧ p.toNat < 0x62a9c0 + 22 := hp
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

end Kernel.Proofs.Direct.SlotModel.SysTransition.PipeEffects.FdRow

namespace Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd EndAtW WideTick)
open Kernel.Proofs.Direct.RunGuardCold (StrongParkTick)
open Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead (BodyCode)
open SlotModel.FsRecovery.Close (ReleaseP ReleaseAll UsedBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def TameEv (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Check :=
  fun t x y o => ∃ (i : Fin 16) (J : Addr → UInt8 → Prop),
    BodyCode (i ≠ 0) (FsRun.FamilyFiles.VisitStatPath.PhysKeepF) J w e sig t x y o ∧
    StrongParkTick w e sig b t x y o ∧
    (∀ p v, J p v → ¬ Direct.HighCert.Dma p) ∧ (∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) ∧
    (i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 x.cpu.CR3 = some v → v = 0)

def TameW (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Check :=
  fun t x y o => RunGuardCold.Fresh.Tick w e sig b t x y o ∧ TameEv w e sig b t x y o

theorem codeDown {C : Prop} {J : Addr → UInt8 → Prop} {w : InitialWorld} {e : PlatformEnv}
    {sig : SignalSchedule} {k : Nat} {a c : PlatformState} {o : StepObs}
    (s : BodyCode C (FsRun.FamilyFiles.VisitStatPath.PhysKeepF) J w e sig k a c o) :
    BodyCode C SlotModel.SysTransition.PhysKeep J w e sig k a c o := by
  obtain ⟨⟨ctl,⟨⟨⟨stores,mx⟩,reads⟩,slot⟩,rx⟩,skip⟩ := s
  exact ⟨⟨ctl,⟨⟨⟨fun p v mem hp => stores p v mem (.inl hp),mx⟩,reads⟩,slot⟩,rx⟩,skip⟩

theorem TameEv.down {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {t : Nat} {x y : PlatformState} {o : StepObs} (h : TameEv w e sig b t x y o) :
    VisitDescriptor.Fresh.TameEv w e sig b t x y o := by
  obtain ⟨i,J,bc,pk,d,n,r⟩ := h
  exact ⟨i,J,codeDown bc,pk,d,n,r⟩

theorem TameEv.filter {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {t : Nat} {x y : PlatformState} {o : StepObs} (hw : valid w) (h : TameEv w e sig b t x y o) :
    Frame (FsRun.FamilyFiles.VisitStatPath.FilterBytes) x.cpu.external y.cpu.external := by
  obtain ⟨_,_,bc,_⟩ := h
  exact SlotModel.SysTransition.PipeEffects.FdRow.filterFrame hw (SlotModel.SysTransition.CodeCheck.control bc).1
    (fun p v mem hp => (SlotModel.SysTransition.CodeCheck.check bc).1.1.1.1 p v mem (.inr hp))

def PhysEv (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Check :=
  fun t x y o => (∃ P, (∀ p, Window 0x62a9c0 22 p → P p) ∧
    (∀ p, ReleaseP U p → P p) ∧
    Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf P w e sig t x y o) ∨ TameEv w e sig b t x y o

theorem PhysEv.filter {U : Fin 4 → Prop} {t : Nat} {x y : PlatformState} {o : StepObs} {w : InitialWorld} {e : PlatformEnv}
    {sig : SignalSchedule} {b : PlatformState} (hw : valid w) (h : PhysEv U w e sig b t x y o) :
    Frame (FsRun.FamilyFiles.VisitStatPath.FilterBytes) x.cpu.external y.cpu.external := by
  rcases h with ⟨P,sub,_,s⟩ | t
  · exact FsRun.FamilyFiles.VisitStatPath.Leaf.filter sub s
  · exact t.filter hw

theorem PhysEv.plain {U : Fin 4 → Prop} {t : Nat} {x y : PlatformState} {o : StepObs} {w : InitialWorld} {e : PlatformEnv}
    {sig : SignalSchedule} {b : PlatformState} (h : PhysEv U w e sig b t x y o) :
    VisitDescriptor.Fresh.PhysEv w e sig b t x y o := by
  rcases h with ⟨P,_,_,s⟩ | t
  · exact .inl ⟨P,s⟩
  · exact .inr t.down

theorem leafRelease {P : Addr → Prop} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {t : Nat} {x y : PlatformState} {o : StepObs}
    (s : Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf (fun p => P p ∨ Window 0x62a9c0 22 p) w e sig t x y o) :
    Registry.PC.Avoid.Step P w e sig t x y o :=
  have h := Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf.original s
  ⟨h.1.mono fun _ hp => .inl hp,h.2⟩

def Pipe2Tick (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check :=
  fun t x y o => RunGuardCold.Fresh.Pipe2Tick U w e sig b t x y o ∧ PhysEv U w e sig b t x y o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c d : PlatformState} {l l1 l2 t : Nat} {i : Fin 16} {U : Fin 4 → Prop} {o : StepObs}

theorem Pipe2Tick.wide (s : Pipe2Tick U w e sig b t h c o) : WideTick w e sig b t h c o :=
  s.1.wide

structure Pipe2Seg (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (l : Nat) (h : PlatformState) (l2 : Nat) (c : PlatformState) : Prop where
  body : Span e sig (Pipe2Tick U w e sig b) l h l2 c
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  kept : SlotModel.Kept h c
  data : SlotModel.DataKept h c
  backing : Direct.HighCert.Backing h.cpu.external c.cpu.external
  tables : UserRun.TableFrame h c
  memory : UserRun.UserMemory h.cpu.external → UserRun.UserMemory c.cpu.external
  prior : UserRun.Prior sig l h → UserRun.Prior sig l2 c
  mx : FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR

theorem Pipe2Seg.ofOrig (s : RunGuardCold.Fresh.Pipe2Seg U w e sig b l h l2 c)
    (body : Span e sig (Pipe2Tick U w e sig b) l h l2 c) : Pipe2Seg U w e sig b l h l2 c :=
  ⟨body,s.ready,s.kernel,s.kept,s.data,s.backing,s.tables,s.memory,s.prior,s.mx⟩

theorem Pipe2Seg.ofLeaf
    (hist : Span e sig (Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf (fun p => ReleaseP U p ∨ Window 0x62a9c0 22 p) w e sig) l h l2 c)
    (start : SlotModel.Ready w e h) (finish : SlotModel.Ready w e c)
    (kc : SlotModel.KernelState c) (kp : SlotModel.Kept h c) (dk : SlotModel.DataKept h c) :
    Pipe2Seg U w e sig b l h l2 c :=
  Pipe2Seg.ofOrig
    (RunGuardCold.Fresh.Pipe2Seg.ofRelease (hist.map fun _ _ _ _ _ s => leafRelease s)
      start finish kc kp dk)
    (hist.map fun _ _ _ _ _ s => ⟨.inr (leafRelease s),.inl ⟨_,fun _ hp => .inr hp,fun _ hp => .inl hp,s⟩⟩)

theorem Pipe2Seg.follow {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : Registry.PC.Avoid.OtherCert (VisitDescriptor.PF.ReleaseP U) n x Q) :
    Resume.PlanCost e sig (Pipe2Tick U w e sig b) n l h (fun l2 c =>
      Pipe2Seg U w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := (Registry.PC.Avoid.followOther (sig := sig) (i := l)
    (Widen.input fun _ hp => hp.elim FsRecovery.Close.ReleaseP.input fun w => SlotModel.Workspace.input (.inl ⟨by unfold Window at w; omega,by unfold Window at w; omega⟩)) (SlotModel.kernelHandler he)
    rd kc cert mt).history
  refine (plan.map (Q := Pipe2Tick U w e sig b)
    fun _ _ _ _ _ s => ⟨.inr (leafRelease s),.inl ⟨_,fun _ hp => .inr hp,fun _ hp => .inl hp,s⟩⟩).weaken ?_
  rintro l2 c ⟨span,_,rd2,kc2,kp2,dk2,_,y,hy,my⟩
  exact ⟨Pipe2Seg.ofLeaf span rd rd2 kc2 kp2 dk2,y,hy,my⟩

theorem Pipe2Seg.followAll {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : Registry.PC.Avoid.OtherCert VisitDescriptor.PF.ReleaseAll n x Q) :
    Resume.PlanCost e sig (Pipe2Tick U w e sig b) n l h (fun l2 c =>
      Pipe2Seg U w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := (Registry.PC.Avoid.followOther (sig := sig) (i := l)
    (Widen.input fun _ hp => hp.elim FsRecovery.Close.ReleaseP.input fun w => SlotModel.Workspace.input (.inl ⟨by unfold Window at w; omega,by unfold Window at w; omega⟩)) (SlotModel.kernelHandler he)
    rd kc cert mt).history
  refine (plan.map (Q := Pipe2Tick U w e sig b)
    fun _ _ _ _ _ s => ⟨.inr (RunGuardCold.Fresh.pipe2StepAll (leafRelease s)),
      .inl ⟨_,fun _ hp => .inr hp,fun _ hp => .inl (ReleaseAll.of hp),s⟩⟩).weaken ?_
  rintro l2 c ⟨span,_,rd2,kc2,kp2,dk2,_,y,hy,my⟩
  have orig := RunGuardCold.Fresh.Pipe2Seg.ofRelease (U := U) (b := b)
    (span.map fun _ _ _ _ _ s => RunGuardCold.Fresh.pipe2StepAll (leafRelease s)) rd rd2 kc2 kp2 dk2
  exact ⟨Pipe2Seg.ofOrig orig
    (span.map fun _ _ _ _ _ s => ⟨.inr (RunGuardCold.Fresh.pipe2StepAll (leafRelease s)),
      .inl ⟨_,fun _ hp => .inr hp,fun _ hp => .inl (ReleaseAll.of hp),s⟩⟩),
    y,hy,my⟩

theorem Pipe2Seg.widen {n : Nat} {R : Nat → PlatformState → Prop}
    (plan : Resume.PlanCost e sig (TameW w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧ R l2 c)) :
    Resume.PlanCost e sig (Pipe2Tick U w e sig b) n l h (fun l2 c => Pipe2Seg U w e sig b l h l2 c ∧ R l2 c) := by
  refine (plan.history.map (Q := Pipe2Tick U w e sig b) fun _ _ _ _ _ t => ⟨.inl t.1,.inr t.2⟩).weaken ?_
  rintro l2 c ⟨span,_,seg,r⟩
  exact ⟨Pipe2Seg.ofOrig (RunGuardCold.Fresh.Pipe2Seg.ofSeg seg)
    (span.map fun _ _ _ _ _ t => ⟨.inl t.1,.inr t.2⟩),r⟩

end Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical

namespace Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.Direct.RunGuardCold (StrongParkTick)
open Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead (BodyCode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {n l m : Nat} {i : Fin 16} {Q : View → Prop}
  {J : Addr → UInt8 → Prop} {R : Resume.Post}

theorem pairedWeakF (base : PlatformState)
    (path : Resume.PlanCost e sig (BodyCode (i ≠ 0) FsRun.FamilyFiles.VisitStatPath.PhysKeepF J w e sig) m l h R)
    (hm : restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (hw : valid w) (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (fun t u v o =>
      BodyCode (i ≠ 0) FsRun.FamilyFiles.VisitStatPath.PhysKeepF J w e sig t u v o ∧ (StrongParkTick w e sig base t u v o ∧
        (i = 0 → ∀ s : Fin 16, c6iMetalLayout.activeSlotOfCR3 u.cpu.CR3 = some s → s = 0)))
      m l h R := by
  have carry := costCarry (X := fun t u _ _ => ReadsAt e sig t u ∧
      (i = 0 → ∀ s : Fin 16, c6iMetalLayout.activeSlotOfCR3 u.cpu.CR3 = some s → s = 0))
    (H := fun _ u => i = 0 → ∀ s : Fin 16, c6iMetalLayout.activeSlotOfCR3 u.cpu.CR3 = some s → s = 0)
    path root (by
      intro t u v obs _ hit cr
      have same : v.cpu.CR3 = u.cpu.CR3 := (CodeCheck.control hit).1.kept.root
      refine ⟨⟨?_,cr⟩,fun z s act => cr z s (by rw [← same]; exact act)⟩
      by_cases z : i = 0
      · apply reads_service
        intro slot active
        rw [(SlotModel.Kept.raise u (sig t)).root] at active
        exact cr z slot active
      exact (CodeCheck.check hit).1.1.2 z)
  have pair := PipeEffects.pairedPlan base carry
    (fun hit => ⟨⟨CodeCheck.control hit.1,(CodeCheck.check (codeDown hit.1)).1.1.1,
      fun _ => hit.2.1⟩,CodeCheck.skip hit.1⟩) hm hw dma nic
  exact (pair.map fun _ _ _ _ _ hit => ⟨hit.1.1,hit.2,hit.1.2.2⟩).weaken fun out => out.1.2.2.1

theorem pipe2TrackSeg (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (track : ∀ {C : Prop}, (C → i ≠ 0) → SlotModel.HighCert.ATrackS w C FsRun.FamilyFiles.VisitStatPath.PhysKeepF (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) n (view h) Q) :
    Resume.PlanCost e sig (TameW w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) := by
  have code := ATrackS.trapCodeS (e := e) (sig := sig) (track (C := i ≠ 0) id)
  have planb := followCodeXK (I := fun _ _ => True) (i := l) code (Trap.handler (sig := sig) he)
    ready (.inl kc.segments) (.refl _) (.refl _)
    (SlotModel.UserCopy.Bulk.slotStores.protects ready.world true i) Direct.HighCert.Policy.none trivial
    (fun p => TameKcS.pause p fun q hp => by
      rcases hp with hp | hp
      · exact PhysKeep.nmi hp
      · have r : 0x62a9c0 ≤ q.toNat ∧ q.toNat < 0x62a9c0 + 22 := hp
        rw [InterruptFrame.inside]
        omega) kc.cs
  have paired := pairedWeakF b planb hm root hw slotStores_dma (slotStores_nic hw)
  refine (paired.history.map (Q := TameW w e sig b) fun _ _ _ _ _ hit =>
    ⟨.inr (.inr hit.2.1),i,_,hit.1,hit.2.1,slotStores_dma,slotStores_nic hw,hit.2.2⟩).weaken ?_
  rintro l2 c2 ⟨body,_,⟨⟨_,res2⟩,kc2⟩⟩
  exact SegEnd.ofTrap kc (body.map fun _ _ _ _ _ hit => .inr (.inr hit.2.1))
    (body.map fun _ _ _ _ _ hit => (CodeCheck.control hit.1).1)
    (RunGuardCold.mxcsrSpan body fun hit => (CodeCheck.check hit.1).1.1.1.2) res2 kc2

theorem pipe2StackSeg (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (cert : SlotModel.StackCopy.SCertX n (view h) Q) :
    Resume.PlanCost e sig (TameW w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) :=
  pipe2TrackSeg (i := i) he hw ready kc hm root fun _ =>
    SlotModel.HighCert.ATrackS.ofStack cert FsRun.FamilyFiles.VisitStatPath.PhysKeepF.kstack

end Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical
