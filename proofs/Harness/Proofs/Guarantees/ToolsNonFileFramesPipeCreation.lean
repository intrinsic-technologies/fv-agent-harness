import Harness.Proofs.ProcessWorkspaceInputs
import Harness.Proofs.Guarantees.ClosureLaunch
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessFilesChmodSource
import Kernel.Proofs.ProcessFilesReply
import Kernel.Proofs.ProcessPipeCallFollow
import Kernel.Proofs.ProcessPipeCallReadFrame
import Kernel.Proofs.ProcessSwitchImageFdPipe
import Kernel.Proofs.ProcessSwitchRoutes

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option pp.structureInstances false

namespace Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PipeCreation
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath (PhysKeepF)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.StackCopy
open Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2 (AtCopy copyCalled copyRequestA copyLowA copy_frameA
  outs_nat words_frame)
open Kernel.Proofs.Direct.ProcessPipeCall (target addressKeep)
open PF (outs_physF)

variable {i : Fin 16} {x u : View} {w : InitialWorld} {m : Ram} {va : Addr}

theorem copyDescriptorsWithFrame (hw : valid w) (h : AtCopy i x)
    (dest : x.regs[6] = va) (tables : Frame (c6iMetalLayout.slotTables i).contains x.ram m)
    (data : Direct.UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram i) (backed : UserRun.SlotBacked x.ram i) (present : Present x.ram) :
    ∃ n, ∀ {C : Prop}, (C → i ≠ 0) →
      HighCert.ATrackS w C PhysKeepF (fun _ => False)
        (target m i va 8) (1 + (n+1)) x
        (Direct.UserCopy.Bulk.Result true i x.regs[6] 0x123fed8 8 0x123fe80 0x202de3 (copyCalled x)) := by
  obtain ⟨n,run⟩ :=
    StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutEntry hw x.ram i x.regs[6] 8
  refine ⟨n,?_⟩
  intro C ci
  refine (HighCert.ATrackS.ofStack
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.callCopyK h)
    PhysKeepF.kstack).bind fun y hy => ?_
  subst hy
  have low := copyLowA h tree backed present
  have hu : Direct.UserCopy.Bulk.user (!true) (copyCalled x) = 0x123fed8 := by
    simp [Direct.UserCopy.Bulk.user,copyCalled,View.put]
    exact h.src
  have dx : (copyCalled x).regs[2] = 0x123fed8 := by
    simp [copyCalled,View.put]
    exact h.src
  refine run (copyRequestA h data) ?_ ?_ ci ?_ PhysKeepF.kstack
    PhysKeepF.lt32 outs_physF (fun _ _ => low.offKey hw) ?_
  · intro _ _
    rw [hu]
    exact low.buffers (fun _ => False) true
  · rintro _ _ p v ⟨d,hd,hit,_⟩
    have fr : Frame (c6iMetalLayout.slotTables i).contains x.ram (copyCalled x).ram :=
      (copy_frameA h).mono fun q hq => by
        have := UserState.slot_tables hq
        unfold Window
        omega
    rw [dest] at hit
    exact ⟨d,hd,(addressKeep tree tables).mp ((addressKeep tree fr).mpr hit)⟩
  · intro _ k hk hit
    have hk8 : k < 8 := by simpa using hk
    have bk := outs_nat k hk8
    have hi := Kernel.Proofs.Direct.UserCopy.Bulk.slot_high hit
    omega
  · rw [dx]
    exact SysTransition.rxOut_low (by decide)

theorem returnAfterDescriptorCopy (hw : valid w) (h : AtCopy i x)
    (dest : x.regs[6] = va) (tables : Frame (c6iMetalLayout.slotTables i).contains x.ram m)
    (data : Direct.UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram i) (backed : UserRun.SlotBacked x.ram i) (present : Present x.ram)
    (words : Direct.UserCopy.Words 0x123fee8 0x200cae u x.ram) :
    ∃ n, ∀ {C : Prop}, (C → i ≠ 0) →
      HighCert.ATrackS w C PhysKeepF (fun _ => False)
        (target m i va 8) n x (fun z => ∃ y v,
          Direct.UserCopy.Bulk.Result true i x.regs[6] 0x123fed8 8 0x123fe80 0x202de3 (copyCalled x) y ∧
          KeepsRegs [4] y.regs v.regs ∧ v.ram = y.ram ∧
          Direct.UserCopy.Returned 0x123fee8 0x200cae u v z) := by
  obtain ⟨n,run⟩ := copyDescriptorsWithFrame hw h dest tables data tree backed present
  refine ⟨1 + (n+1) + 9,fun ci => (run ci).bind fun y r => ?_⟩
  have sp : y.regs[4] = 0x123fed0 := r.sp.trans (by decide)
  have fr : Frame (fun p => ¬ Window 0x123fec8 8 p ∧ ¬ Direct.UserCopy.Bulk.scratch 0x123fe80 p ∧
      ¬ Direct.UserCopy.Bulk.dest true i 0x123fed8 (8 : Addr).toNat p) x.ram y.ram :=
    ((copy_frameA h).mono fun _ hp => hp.1).trans (r.frame.mono fun _ hp => hp.2)
  have wy := words_frame words fr fun p lo hi => ⟨fun w => by unfold Window at w; omega,
    fun s => by
      unfold Direct.UserCopy.Bulk.scratch Window at s
      rw [show ((0x123fe80 : Addr) - 16).toNat = 0x123fe70 from rfl] at s
      omega,
    fun d => by
      have c : (c6iMetalLayout.slotRange i).contains p := by
        simpa [Direct.UserCopy.Bulk.dest] using d
      have := Direct.UserCopy.Bulk.slot_high c
      omega⟩
  exact (HighCert.ATrackS.ofStack
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.jumpEpilogueK r.pc sp wy)
    PhysKeepF.kstack).weaken fun z ⟨v,keep,ram,ret⟩ => ⟨y,v,r,keep,ram,ret⟩

end Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PipeCreation

namespace Kernel.Proofs.Direct.ProcessSwitch.Fd.PipeCreation
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable
open SlotModel.SysTransition
open SlotModel.VisitDescriptor
open SlotModel.VisitDescriptor.Pipe2Physical (Pipe2Seg leafRelease)
open SlotModel.FsRecovery.Close (ReleaseAll ReleaseP)
open NetRun.DenialVisit (Widen Leaf)
open RunGuardCold.Fresh (SegEnd)
open ProcessPipeCall (target)

def Outside (src : PlatformState) (i : Fin 16) (va : Addr) (p : Addr) : Prop :=
  (c6iMetalLayout.slotRange i).contains p ∧ ¬ ProcessView.Buffer src i va.toNat 8 p

def Copy (src : PlatformState) (va : Addr) (i : Fin 16) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) : Check := fun k a c o =>
  Pipe2Physical.TameW w e sig b k a c o ∧ Frame (Outside src i va) a.cpu.external c.cpu.external

def Tick (src : PlatformState) (va : Addr) (i : Fin 16) (U : Fin 4 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Check := fun k a c o =>
  Pipe2Physical.Pipe2Tick U w e sig b k a c o ∧ Frame (Outside src i va) a.cpu.external c.cpu.external

variable {src : PlatformState} {va : Addr}

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {n l : Nat} {i : Fin 16} {Q : View → Prop}

private theorem frameTick {k : Nat} {a c : PlatformState} {o : StepObs} (hw : valid w)
    (tr : SlotModel.HighCert.TrapSecure (fun _ => False) (target src.cpu.external i va 8)
      w e sig k a c o) : Frame (Outside src i va) a.cpu.external c.cpu.external := by
  have avoid : StoresAvoid (Outside src i va) e sig k a := by
    rintro p v mem ⟨slot,miss⟩
    have safe := SlotModel.NanoTime.slot_outside hw i p slot
    exact miss (tr.journal mem safe.2 safe.1.1)
  obtain ⟨_,ret,cpu⟩ := RunService.cpu_frame tr.replays avoid
  exact cpu.trans (device_frame_on tr.edge ret tr.dma (trap_bar tr)
    fun _ hp nic => RunSecurity.nic_outside_slot hw nic i hp.1)

theorem track (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (path : ∀ {C : Prop}, (C → i ≠ 0) → SlotModel.HighCert.ATrackS w C
      SlotModel.FsRun.FamilyFiles.VisitStatPath.PhysKeepF (fun _ => False)
      (target src.cpu.external i va 8) n (view h) Q) :
    Resume.PlanCost e sig (Copy src va i w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) := by
  have code := ATrackS.trapCodeS (e := e) (sig := sig) (path (C := i ≠ 0) id)
  have plan := followCodeXK (I := fun _ _ => True) (i := l) code (SlotModel.Trap.handler (sig := sig) he)
    ready (.inl kc.segments) (.refl _) (.refl _)
    (targetSafe hw) Direct.HighCert.Policy.none trivial
    (fun p => TameKcS.pause p fun q hp => by
      rcases hp with hp | hp
      · exact PhysKeep.nmi hp
      · have r : 0x62a9c0 ≤ q.toNat ∧ q.toNat < 0x62a9c0 + 22 := hp
        rw [InterruptFrame.inside]
        omega) kc.cs
  have stores : ∀ p v, target src.cpu.external i va 8 p v →
      SlotModel.UserCopy.Bulk.slotStores true i p v := by
    rintro p v ⟨_,_,hit⟩
    exact ⟨rfl,userByteAddress_in_slot hit⟩
  have dma := fun p v h => slotStores_dma p v (stores p v h)
  have nic := fun p v h => slotStores_nic hw p v (stores p v h)
  have paired := Pipe2Physical.pairedWeakF b plan hm root hw dma nic
  refine (paired.history.map (Q := Copy src va i w e sig b) fun _ _ _ _ _ hit =>
    ⟨⟨.inr (.inr hit.2.1),i,_,hit.1,hit.2.1,dma,nic,hit.2.2⟩,
      frameTick hw (CodeCheck.control hit.1).1⟩).weaken ?_
  rintro l2 c2 ⟨body,_,⟨⟨_,res2⟩,kc2⟩⟩
  exact SegEnd.ofTrap kc (body.map fun _ _ _ _ _ hit => .inr (.inr hit.2.1))
    (body.map fun _ _ _ _ _ hit => (CodeCheck.control hit.1).1)
    (RunGuardCold.mxcsrSpan body fun hit => (CodeCheck.check hit.1).1.1.1.2) res2 kc2

theorem stack (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (cert : SlotModel.StackCopy.SCertX n (view h) Q) :
    Resume.PlanCost e sig (Copy src va i w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧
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
    Tick src va i U w e sig b k a c o := by
  refine ⟨⟨.inr step,.inl ⟨fun p => P p ∨ Window 0x62a9c0 22 p,fun _ hp => .inr hp,?_⟩⟩,
    fun p hp => dispatch hw (.inr step.1.kernel) i p (.inl hp.1)⟩
  first
  | exact s
  | exact ⟨fun p hp => .inl (_sub p hp),s⟩

theorem follow {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : Registry.PC.Avoid.OtherCert (SlotModel.VisitDescriptor.PF.ReleaseP U) n x Q) :
    Resume.PlanCost e sig (Tick src va i U w e sig b) n l h (fun l2 c =>
      Pipe2Seg U w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := (Registry.PC.Avoid.followOther (sig := sig) (i := l)
    (Widen.input fun _ hp => hp.elim SlotModel.FsRecovery.Close.ReleaseP.input fun w =>
      SlotModel.Workspace.input (.inl ⟨by unfold Window at w; omega,by unfold Window at w; omega⟩))
    (SlotModel.kernelHandler he) rd kc cert mt).history
  refine (plan.map (Q := Tick src va i U w e sig b)
    fun _ _ _ _ _ s => release i rd.world (fun _ h => h) s (leafRelease s)).weaken ?_
  rintro l2 c ⟨span,_,rd2,kc2,kp2,dk2,_,y,hy,my⟩
  exact ⟨Pipe2Seg.ofLeaf span rd rd2 kc2 kp2 dk2,y,hy,my⟩

theorem followAll {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : Registry.PC.Avoid.OtherCert SlotModel.VisitDescriptor.PF.ReleaseAll n x Q) :
    Resume.PlanCost e sig (Tick src va i U w e sig b) n l h (fun l2 c =>
      Pipe2Seg U w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := (Registry.PC.Avoid.followOther (sig := sig) (i := l)
    (Widen.input fun _ hp => hp.elim SlotModel.FsRecovery.Close.ReleaseP.input fun w =>
      SlotModel.Workspace.input (.inl ⟨by unfold Window at w; omega,by unfold Window at w; omega⟩))
    (SlotModel.kernelHandler he) rd kc cert mt).history
  refine (plan.map (Q := Tick src va i U w e sig b)
    fun _ _ _ _ _ s => release i rd.world (fun _ hp => ReleaseAll.of hp) s
      (RunGuardCold.Fresh.pipe2StepAll (leafRelease s))).weaken ?_
  rintro l2 c ⟨span,_,rd2,kc2,kp2,dk2,_,y,hy,my⟩
  have orig := RunGuardCold.Fresh.Pipe2Seg.ofRelease (U := U) (b := b)
    (span.map fun _ _ _ _ _ s => RunGuardCold.Fresh.pipe2StepAll (leafRelease s)) rd rd2 kc2 kp2 dk2
  exact ⟨Pipe2Seg.ofOrig orig (span.map fun _ _ _ _ _ s =>
    (release (src := src) (va := va) i rd.world (fun _ hp => ReleaseAll.of hp) s
      (RunGuardCold.Fresh.pipe2StepAll (leafRelease s))).1),y,hy,my⟩

theorem widen {n : Nat} {R : Nat → PlatformState → Prop}
    (plan : Resume.PlanCost e sig (Copy src va i w e sig b) n l h
      (fun l2 c => SegEnd w e sig b l h l2 c ∧ R l2 c)) :
    Resume.PlanCost e sig (Tick src va i U w e sig b) n l h
      (fun l2 c => Pipe2Seg U w e sig b l h l2 c ∧ R l2 c) := by
  refine (plan.history.map (Q := Tick src va i U w e sig b) fun _ _ _ _ _ t =>
    ⟨⟨.inl t.1.1,.inr t.1.2⟩,t.2⟩).weaken ?_
  rintro l2 c ⟨span,_,seg,r⟩
  exact ⟨Pipe2Seg.ofOrig (RunGuardCold.Fresh.Pipe2Seg.ofSeg seg)
    (span.map fun _ _ _ _ _ t => ⟨.inl t.1.1,.inr t.1.2⟩),r⟩

end

open RunGuardCold.Fresh

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c0 : PlatformState} {l l0 : Nat} {i : Fin 16} {U : Fin 4 → Prop} {x u y ys : View}

private theorem pipe2Epi (ctx : Pipe2Ctx w e i a h x) (mid : Pipe2Physical.Pipe2Mid U w e sig b i l h x u l0 c0)
    (my : Matches y (view c0)) (pc : y.pc = 0x202d09) (sp : y.regs[4] = 0x123fed0)
    (rax : y.regs[0] = 0xffffffffffffffea ∨ y.regs[0] = 0xfffffffffffffff2 ∨
      y.regs[0] = 0xffffffffffffffe8) :
    ∃ m, Resume.PlanCost e sig (Tick h x.regs[6] i U w e sig b) m l0 c0
      (fun l2 c => Pipe2Physical.Pipe2Done U w e sig b i l h x l2 c) := by
  obtain ⟨ready,hm,root,_,_⟩ := ctx.at (DescriptorPhysical.segOrig mid.seg) mid.keep
  have r (t : Nat) (ht : t < 32) : (view c0).regs[t] = y.regs[t] := by rw [my.regs]
  have pc0 : (view c0).pc = 0x202d09 := my.pc.trans pc
  have sp0 : (view c0).regs[4] = 0x123fed0 := (r 4 (by decide)).trans sp
  have cert := SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.epilogueK pc0 sp0 mid.words
  refine ⟨8,(widen i (U := U) (stack (b := b) (l := l0) (i := i) ctx.he ctx.hw
    ready mid.seg.kernel hm root cert)).weaken ?_⟩
  rintro l2 c ⟨seg2,z,⟨v,keep4,ram,ret⟩,mem,pcz,regsz⟩
  have zr (t : Nat) (ht : t < 32) : (view c).regs[t] = z.regs[t] := by rw [regsz]
  have back (q : Addr) : peek z.ram q = peek c0.cpu.external q :=
    congrArg (fun m => peek m q) (ret.mem.trans ram)
  have keepC : Frame (Pipe2Keep i) c0.cpu.external c.cpu.external :=
    fun q hq => (mem q hq.1).trans (back q)
  have recC : Frame FsRun.Records c0.cpu.external c.cpu.external :=
    fun q hq => (mem q (FsRun.Records.input hq)).trans (back q)
  have ax : (view c).regs[0] = y.regs[0] := by
    rw [zr 0 (by decide),ret.regs 0 (by decide) (by decide),keep4 0 (by decide) (by decide),
      r 0 (by decide)]
  refine ⟨mid.seg.trans seg2,pcz.trans ret.pc,?_,?_,?_,mid.keep.trans keepC,
    fun rt => rt.frame (mid.recs.trans recC),?_,
    .inl (FsRun.TableBytes.channels ((mid.recs.trans recC).mono fun _ => FsRun.TableBytes.records))⟩
  · exact (zr 4 (by decide)).trans (ret.sp.trans (by decide))
  · rw [zr 3 (by decide),ret.bx]
    exact mid.saves 3 (by decide) (by decide)
  · rw [zr 15 (by decide),ret.r15]
    exact mid.saves 15 (by decide) (by decide)
  · rw [ax]
    rcases rax with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h1))

private theorem pipe2Tail (ctx : Pipe2Ctx w e i a h x)
    (tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external)
    (hU : ∀ r, U r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r)
    (mid : Pipe2Physical.Pipe2Mid U w e sig b i l h x u l0 c0) (my : Matches ys (view c0))
    (pc : ys.pc = 0x202d7e) (sp : ys.regs[4] = 0x123fed0) (bp : ys.regs[5] = 0x123ff10)
    (array : ys.regs[3] = x.regs[6])
    (r14 : ys.regs[14] = KernelObjects.FdPipe.procAddr i) {f0 f1 : Nat} (lt : f0 < f1) (hf1 : f1 < 32)
    (ax : ys.regs[0] = BitVec.ofNat 64 f0) (r12 : ys.regs[12] = BitVec.ofNat 64 f1)
    (first : KernelObjects.FdPipe.firstFree ys.ram (KernelObjects.FdPipe.procAddr i) 0 32 = BitVec.ofNat 64 f0)
    (second : KernelObjects.FdPipe.firstFree ys.ram (KernelObjects.FdPipe.procAddr i) (f0+1) (32-(f0+1)) =
      BitVec.ofNat 64 f1) :
    ∃ m, Resume.PlanCost e sig (Tick h x.regs[6] i U w e sig b) m l0 c0
      (fun l2 c => Pipe2Physical.Pipe2Done U w e sig b i l h x l2 c) := by
  have hw := ctx.hw
  have hf0 : f0 < 32 := by omega
  have recY : Frame FsRun.Records h.cpu.external ys.ram :=
    mid.recs.trans (inputs_back my.mem fun _ hq => FsRun.Records.input hq)
  have keepY : Frame (Pipe2Keep i) h.cpu.external ys.ram :=
    mid.keep.trans (inputs_back my.mem fun _ hq => hq.1)
  have tabY : Frame FsRun.TableBytes h.cpu.external ys.ram :=
    recY.mono fun _ => FsRun.TableBytes.records
  have wordsY := words_back mid.words my.mem
  have out : ∀ q, KernelObjects.FdPipe.PipeCreate.firstPipe ys.ram 0 16 = some q →
      ∀ r : Fin 4, r.val = q → ¬ U r := by
    intro q hq r hr hu
    obtain ⟨_,_,zero,_⟩ := SlotModel.FsRun.Pipe2.firstPipe_some hq
    have used := hU r hu
    unfold SlotModel.FsRecovery.Close.UsedAt at used
    have area := FsRun.TableBytes.pipe ⟨r.val,by omega⟩
    have same : ramReadU32 ys.ram (Transport.pipeAddr FsRun.lm r.val) =
        ramReadU32 a.cpu.external (Transport.pipeAddr FsRun.lm r.val) :=
      LoaderSpan.word32 (tabA.trans tabY) _ (fun j hj => area.byte j (by omega))
    have ld := PrepMap.load32 ys.ram (a := Transport.pipeAddr FsRun.lm r.val)
      (by have := FsRun.pipe_nat (p := r.val) (by omega); omega)
    rw [same,used] at ld
    subst hr
    unfold FsRun.Create.used at zero
    rw [zero] at ld
    exact absurd ld (by decide)
  obtain ⟨n1,cert1⟩ := PF.callA (U := U) pc sp bp out
  refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Pipe2Physical.Pipe2Done U w e sig b i l h x l2 c)
    (follow i (b := b) (l := l0) ctx.he mid.seg.ready mid.seg.kernel my cert1) ?_).elim fun _ pl => ⟨_,pl⟩
  rintro l1 c1 ⟨seg1,wv,cd,m1⟩
  rcases cd.result with ⟨pc1,ax1,fr1⟩ | ⟨pc1,ax1,q,j1,j2,m0,fp,rows,fr0,ram1⟩
  ·
    have mid1 : Pipe2Physical.Pipe2Mid U w e sig b i l h x u l1 c1 :=
      ⟨mid.seg.trans seg1,
        (keepY.trans (fr1.mono fun p hp => keep_window (by decide) (by decide) p hp)).trans
          (m1.mem.mono fun _ hq => hq.1),
        (recY.trans (fr1.mono fun p hp => records_window (by decide) p hp)).trans
          (m1.mem.mono fun _ hq => FsRun.Records.input hq),
        words_inputs (SlotModel.FsRun.Pipe2.words_frame wordsY fr1 fun p lo hi w => by
          unfold Window at w; omega) m1.mem,
        mid.saves⟩
    exact ProcessSwitch.Fd.PipeCreation.pipe2Epi ctx mid1 m1 pc1 cd.sp (.inr (.inr ax1))
  ·
    have hq : q < 16 := by
      have := (SlotModel.FsRun.Pipe2.firstPipe_some fp).2.1
      omega
    obtain ⟨_,_,unusedQ,_⟩ := SlotModel.FsRun.Pipe2.firstPipe_some fp
    have cert2 := PF.installsA (U := U) (p := i) pc1 cd.sp (cd.bp.trans bp)
      (cd.r14.trans r14) (cd.r13.trans ax) (cd.r12.trans r12) hf0 hf1 rows.lt1 rows.lt2 ram1
    refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Pipe2Physical.Pipe2Done U w e sig b i l h x l2 c)
      (follow i (b := b) (l := l1) ctx.he seg1.ready seg1.kernel m1 cert2) ?_).elim fun _ pl => ⟨_,pl⟩
    rintro l2 c2 ⟨seg2,zc,⟨p2,sp2,dx2,cx2,di2,si2,A0,A1,F0,F1,V0,V1,ramz,a0,a1,_,_⟩,m2⟩
    have r2 (t : Nat) (ht : t < 32) : (view c2).regs[t] = zc.regs[t] := by rw [m2.regs]
    have keepZ : Frame (Pipe2Keep i) ys.ram zc.ram := by
      rw [ramz]
      exact ((((fr0.mono fun p hp => keep_window (by decide) (by decide) p hp).trans
        (keep_alloc (i := i) hq rows.lt1 rows.lt2)).trans
        (keep_installed (i := i) A0 A1 F0 F1 hf0 hf1)).trans
        (keep_stack _ _ _ (by decide) (by decide))).trans (keep_stack _ _ _ (by decide) (by decide))
    have savedZ : Frame SavedArea ys.ram zc.ram := by
      rw [ramz]
      exact ((((fr0.mono fun p hp w => by unfold SavedArea at hp; unfold Window at w; omega).trans
        (saved_alloc hq rows.lt1 rows.lt2)).trans (saved_installed (i := i) A0 A1 F0 F1 hf0 hf1)).trans
        (saved_stack _ _ _ (by decide) (by decide))).trans (saved_stack _ _ _ (by decide) (by decide))
    have seg02 := (mid.seg.trans seg1).trans seg2
    have keep2 : Frame (Pipe2Keep i) h.cpu.external c2.cpu.external :=
      (keepY.trans keepZ).trans (m2.mem.mono fun _ hq => hq.1)
    obtain ⟨ready2,hm2,root2,io2,image2⟩ := ctx.at (DescriptorPhysical.segOrig seg02) keep2
    have at2 : SlotModel.FsRun.Pipe2.AtCopy i (view c2) :=
      ⟨m2.pc.trans p2,(r2 4 (by decide)).trans sp2,
        (r2 7 (by decide)).trans (di2.trans (SlotModel.FsRun.Pipe2.proc_eq i)),
        (r2 2 (by decide)).trans dx2,(r2 1 (by decide)).trans cx2⟩
    have words2 := words_inputs (saved_words wordsY savedZ) m2.mem
    have dest : (view c2).regs[6] = x.regs[6] :=
      (r2 6 (by decide)).trans (si2.trans (cd.bx.trans array))
    have tables : Frame (c6iMetalLayout.slotTables i).contains c2.cpu.external h.cpu.external :=
      fun p hp => (keep2 p (boot_keep (UserState.PageReads.slot hp).1)).symm
    obtain ⟨n3,cert3⟩ := SlotModel.VisitDescriptor.PipeCreation.returnAfterDescriptorCopy hw at2 dest tables
      io2.data (image2.slots i) (io2.slots i) seg02.ready.present words2
    refine ⟨n3,(widen i (U := U) (track (b := b) (l := l2) (i := i) ctx.he hw ready2
      seg2.kernel hm2 root2 fun ci => cert3 ci)).weaken ?_⟩
    rintro l3 c ⟨seg3,z,⟨y,v,res,keep4,ramv,ret⟩,mem,pcz,regsz⟩
    have zr (t : Nat) (ht : t < 32) : (view c).regs[t] = z.regs[t] := by rw [regsz]
    have copyF : Frame (fun p => ¬ Window 0x123fec8 8 p ∧ ¬ Direct.UserCopy.Bulk.scratch 0x123fe80 p ∧
        ¬ Direct.UserCopy.Bulk.dest true i 0x123fed8 (8 : Addr).toNat p) (view c2).ram z.ram := by
      rw [ret.mem,ramv]
      exact ((SlotModel.FsRun.Pipe2.copy_frameA at2).mono fun _ hp => hp.1).trans
        (res.frame.mono fun _ hp => hp.2)
    have keepC : Frame (Pipe2Keep i) c2.cpu.external c.cpu.external :=
      (copyF.mono fun p hp => ⟨keep_window (by decide) (by decide) p hp,keep_copy p hp⟩).trans
        (mem.mono fun _ hq => hq.1)
    have recC : Frame FsRun.Records zc.ram c.cpu.external :=
      ((m2.mem.mono fun _ hq => FsRun.Records.input hq).trans
        (copyF.mono fun p hp => ⟨records_window (by decide) p hp,records_copy p hp⟩)).trans
        (mem.mono fun _ hq => FsRun.Records.input hq)
    have pre : Frame FsRun.Records h.cpu.external m0 :=
      recY.trans (fr0.mono fun p hp => records_window (by decide) p hp)
    have free0 : memLoad h.cpu.external (Transport.fdAddr FsRun.lm i ⟨f0,hf0⟩) 16 = 0#16 :=
      SlotModel.FsRun.Pipe2.start_cell tabY (k := i) (d := ⟨f0,hf0⟩)
        (SlotModel.FsRun.Pipe2.free_found hf0 (by omega) first)
    have free1 : memLoad h.cpu.external (Transport.fdAddr FsRun.lm i ⟨f1,hf1⟩) 16 = 0#16 :=
      SlotModel.FsRun.Pipe2.start_cell tabY (k := i) (d := ⟨f1,hf1⟩)
        (SlotModel.FsRun.Pipe2.free_found hf1 (by omega) second)
    have zero1 := SlotModel.FsRun.Pipe2.start_row tabY (j := ⟨j1,rows.lt1⟩) rows.free1
    have zero2 := SlotModel.FsRun.Pipe2.start_row tabY (j := ⟨j2,rows.lt2⟩) rows.free2
    have freeQ : memLoad h.cpu.external (Transport.pipeAddr FsRun.lm q) 32 = 0 :=
      (tabY.load (n := 32) (SlotModel.FsRun.Pipe2.table_pipe ⟨q,hq⟩)).symm.trans unusedQ
    have ne : (⟨j1,rows.lt1⟩ : Fin 128) ≠ ⟨j2,rows.lt2⟩ := fun e => rows.ne (congrArg Fin.val e).symm
    have fne : (⟨f0,hf0⟩ : Fin 32) ≠ ⟨f1,hf1⟩ := fun e => Nat.ne_of_lt lt (congrArg Fin.val e)
    have preT : Frame FsRun.TableBytes h.cpu.external m0 := pre.mono fun _ => FsRun.TableBytes.records
    have recCT : Frame FsRun.TableBytes zc.ram c.cpu.external := recC.mono fun _ => FsRun.TableBytes.records
    have ax3 : (view c).regs[0] = y.regs[0] := by
      rw [zr 0 (by decide),ret.regs 0 (by decide) (by decide),keep4 0 (by decide) (by decide)]
    refine ⟨seg02.trans seg3,pcz.trans ret.pc,(zr 4 (by decide)).trans (ret.sp.trans (by decide)),?_,?_,
      keep2.trans keepC,fun rt => SlotModel.FsRun.Pipe2.final_runtime (q := ⟨q,hq⟩)
        (f0 := ⟨f0,hf0⟩) (f1 := ⟨f1,hf1⟩) (j1 := ⟨j1,rows.lt1⟩) (j2 := ⟨j2,rows.lt2⟩) rt pre ramz recC
        a0 a1 ne fne free0 free1 zero1 zero2 (SlotModel.FsRun.Pipe2.start_unused tabY
          (q := ⟨q,hq⟩) unusedQ),?_,
      .inr (SlotModel.FsRun.Pipe2.made_of (q := ⟨q,hq⟩) (f0 := ⟨f0,hf0⟩) (f1 := ⟨f1,hf1⟩)
        (j1 := ⟨j1,rows.lt1⟩) (j2 := ⟨j2,rows.lt2⟩) preT ramz recCT a0 a1 ne fne zero1 zero2 freeQ free0 free1)⟩
    · rw [zr 3 (by decide),ret.bx]
      exact mid.saves 3 (by decide) (by decide)
    · rw [zr 15 (by decide),ret.r15]
      exact mid.saves 15 (by decide) (by decide)
    · rw [ax3]
      rcases res.classify with h0 | hf
      · exact .inr (.inr (.inr h0))
      · exact .inr (.inl (hf.trans rfl))

private theorem pipe2Scans (ctx : Pipe2Ctx w e i a h x)
    (tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external)
    (hU : ∀ r, U r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r)
    (mid : Pipe2Physical.Pipe2Mid U w e sig b i l h x u l0 c0) {z : View} (mz : Matches z (view c0))
    (pc : z.pc = 0x202d18) (sp : z.regs[4] = 0x123fed0) (bp : z.regs[5] = 0x123ff10)
    (array : z.regs[3] = x.regs[6])
    (r14 : z.regs[14] = KernelObjects.FdPipe.procAddr i) :
    ∃ m, Resume.PlanCost e sig (Tick h x.regs[6] i U w e sig b) m l0 c0
      (fun l2 c => Pipe2Physical.Pipe2Done U w e sig b i l h x l2 c) := by
  obtain ⟨n1,cert1⟩ := PF.scansA (U := U) pc r14
  refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Pipe2Physical.Pipe2Done U w e sig b i l h x l2 c)
    (follow i (b := b) (l := l0) ctx.he mid.seg.ready mid.seg.kernel mz cert1) ?_).elim fun _ pl => ⟨_,pl⟩
  rintro l1 c1 ⟨seg1,ys,sd,m1⟩
  have kz (t : Nat) (ht : t < 32) (n0 : t ≠ 0) (n1 : t ≠ 1) (n12 : t ≠ 12) : ys.regs[t] = z.regs[t] :=
    sd.keep t ht (by simp [n0,n1,n12])
  have back : Frame Inputs (view c0).ram ys.ram := by
    rw [sd.ram]
    exact inputs_back mz.mem fun _ hq => hq
  have mid1 : Pipe2Physical.Pipe2Mid U w e sig b i l h x u l1 c1 :=
    ⟨mid.seg.trans seg1,(mid.keep.trans (back.mono fun _ hq => hq.1)).trans (m1.mem.mono fun _ hq => hq.1),
      (mid.recs.trans (back.mono fun _ hq => FsRun.Records.input hq)).trans
        (m1.mem.mono fun _ hq => FsRun.Records.input hq),
      words_inputs (words_inputs mid.words back) m1.mem,mid.saves⟩
  have sp1 : ys.regs[4] = 0x123fed0 :=
    (kz 4 (by decide) (by decide) (by decide) (by decide)).trans sp
  rcases sd.result with ⟨pc1,ax1⟩ | ⟨f0,f1,lt,hf1,pc1,ax1,r12,first,second⟩
  · exact ProcessSwitch.Fd.PipeCreation.pipe2Epi ctx mid1 m1 pc1 sp1 (.inr (.inr (ax1.trans (by decide))))
  · exact ProcessSwitch.Fd.PipeCreation.pipe2Tail ctx tabA hU mid1 m1 pc1 sp1
      ((kz 5 (by decide) (by decide) (by decide) (by decide)).trans bp)
      ((kz 3 (by decide) (by decide) (by decide) (by decide)).trans array)
      ((kz 14 (by decide) (by decide) (by decide) (by decide)).trans r14) lt hf1 ax1 r12
      (by rw [sd.ram]; exact first) (by rw [sd.ram]; exact second)

private theorem pipe2Access (ctx : Pipe2Ctx w e i a h x)
    (tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external)
    (hU : ∀ r, U r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r)
    (mid : Pipe2Physical.Pipe2Mid U w e sig b i l h x u l0 c0)
    (at0 : SlotModel.FsRun.Pipe2.AtAccess i (view c0)) (bp : (view c0).regs[5] = 0x123ff10)
    (array : (view c0).regs[3] = x.regs[6])
    (r14 : (view c0).regs[14] = KernelObjects.FdPipe.procAddr i) :
    ∃ m, Resume.PlanCost e sig (Tick h x.regs[6] i U w e sig b) m l0 c0
      (fun l2 c => Pipe2Physical.Pipe2Done U w e sig b i l h x l2 c) := by
  obtain ⟨ready,hm,root,_,_⟩ := ctx.at (DescriptorPhysical.segOrig mid.seg) mid.keep
  by_cases acc : SlotModel.FsRun.Pipe2.access i (view c0).ram (view c0) = 0
  · obtain ⟨n1,cert1⟩ := SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.accessK at0 (Frame.refl (view c0).ram)
    refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Pipe2Physical.Pipe2Done U w e sig b i l h x l2 c) (widen i (U := U)
      (stack (b := b) (l := l0) (i := i) ctx.he ctx.hw ready mid.seg.kernel hm root cert1)) ?_).elim fun _ pl => ⟨_,pl⟩
    rintro l1 c1 ⟨seg1,z,tz,memz,pcz,regsz⟩
    let z' : View := ⟨z.pc,z.regs,(view c1).flags,z.ram⟩
    have mz : Matches z' (view c1) := ⟨pcz,regsz,rfl,memz⟩
    have kz (t : Nat) (ht : t < 32) (n0 : t ≠ 0) (n1 : t ≠ 1) (n2 : t ≠ 2) (n4 : t ≠ 4) (n6 : t ≠ 6)
        (n7 : t ≠ 7) (n8 : t ≠ 8) (n9 : t ≠ 9) : z.regs[t] = (view c0).regs[t] :=
      tz.regs t ht (by simp [n0,n1,n2,n4,n6,n7,n8,n9])
    have fr : Frame (fun p => ¬ Window 0x123fec0 16 p) (view c0).ram z.ram := tz.frame
    have mid1 : Pipe2Physical.Pipe2Mid U w e sig b i l h x u l1 c1 :=
      ⟨mid.seg.trans seg1,
        (mid.keep.trans (fr.mono fun p hp => keep_window (by decide) (by decide) p hp)).trans
          (memz.mono fun _ hq => hq.1),
        (mid.recs.trans (fr.mono fun p hp => records_window (by decide) p hp)).trans
          (memz.mono fun _ hq => FsRun.Records.input hq),
        words_inputs (SlotModel.FsRun.Pipe2.words_frame mid.words fr fun p lo hi w => by
          unfold Window at w; omega) memz,
        mid.saves⟩
    have pcz' : z'.pc = 0x202d18 := by
      change z.pc = 0x202d18
      rw [tz.pc,ite_eq_left acc]
    exact ProcessSwitch.Fd.PipeCreation.pipe2Scans ctx tabA hU mid1 mz pcz' tz.sp
      ((kz 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans bp)
      ((kz 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans array)
      ((kz 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans r14)
  · obtain ⟨n1,cert1⟩ := SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.accessFailK at0 mid.words acc
    refine ⟨n1,(widen i (U := U) (stack (b := b) (l := l0) (i := i) ctx.he ctx.hw
      ready mid.seg.kernel hm root cert1)).weaken ?_⟩
    rintro l2 c ⟨seg2,z,⟨t,v,tt,keep4,ramv,ret⟩,mem,pcz,regsz⟩
    have zr (k : Nat) (hk : k < 32) : (view c).regs[k] = z.regs[k] := by rw [regsz]
    have fr : Frame (fun p => ¬ Window 0x123fec0 16 p) (view c0).ram z.ram := by
      rw [ret.mem,ramv]
      exact tt.frame
    have keepC : Frame (Pipe2Keep i) c0.cpu.external c.cpu.external :=
      (fr.mono fun p hp => keep_window (by decide) (by decide) p hp).trans (mem.mono fun _ hq => hq.1)
    have recC : Frame FsRun.Records c0.cpu.external c.cpu.external :=
      (fr.mono fun p hp => records_window (by decide) p hp).trans
        (mem.mono fun _ hq => FsRun.Records.input hq)
    have ax : (view c).regs[0] = 0xfffffffffffffff2 := by
      rw [zr 0 (by decide),ret.regs 0 (by decide) (by decide),keep4 0 (by decide) (by decide)]
      exact tt.ax
    refine ⟨mid.seg.trans seg2,pcz.trans ret.pc,(zr 4 (by decide)).trans (ret.sp.trans (by decide)),
      ?_,?_,mid.keep.trans keepC,fun rt => rt.frame (mid.recs.trans recC),.inr (.inl ax),
      .inl (FsRun.TableBytes.channels ((mid.recs.trans recC).mono fun _ => FsRun.TableBytes.records))⟩
    · rw [zr 3 (by decide),ret.bx]
      exact mid.saves 3 (by decide) (by decide)
    · rw [zr 15 (by decide),ret.r15]
      exact mid.saves 15 (by decide) (by decide)

private theorem pipe2Body (ctx : Pipe2Ctx w e i a h x)
    (tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external)
    (hU : ∀ r, U r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r) :
    ∃ m, Resume.PlanCost e sig (Tick h x.regs[6] i U w e sig b) m l h
      (fun l2 c => Pipe2Physical.Pipe2Done U w e sig b i l h x l2 c) := by
  have mt := ctx.entry
  have entryK : Frame (Pipe2Keep i) h.cpu.external x.ram := inputs_back mt.mem fun _ hq => hq.1
  have entryR : Frame FsRun.Records h.cpu.external x.ram :=
    inputs_back mt.mem fun _ hq => FsRun.Records.input hq
  by_cases good : SlotModel.FsRun.Pipe2.flagsOk x
  · have cert := PF.frontA ctx.pc ctx.sp ctx.ret good
    refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Pipe2Physical.Pipe2Done U w e sig b i l h x l2 c)
      (followAll i (U := U) (b := b) (l := l) ctx.he ctx.rd ctx.kc mt cert) ?_).elim fun _ pl => ⟨_,pl⟩
    rintro l1 c1 ⟨seg1,y,fy,m1⟩
    obtain ⟨u,saves,ramu,ramy,words⟩ := fy.saves
    have yr (t : Nat) (ht : t < 32) : (view c1).regs[t] = y.regs[t] := by rw [m1.regs]
    have keepY : Frame (Pipe2Keep i) x.ram y.ram := by
      rw [ramy,← ramu]
      exact keep_saved u
    have recY : Frame FsRun.Records x.ram y.ram := by
      rw [ramy,← ramu]
      exact records_saved u
    have mid1 : Pipe2Physical.Pipe2Mid U w e sig b i l h x u l1 c1 :=
      ⟨seg1,(entryK.trans keepY).trans (m1.mem.mono fun _ hq => hq.1),
        (entryR.trans recY).trans (m1.mem.mono fun _ hq => FsRun.Records.input hq),
        words_inputs words m1.mem,saves⟩
    obtain ⟨_,_,_,io1,_⟩ := ctx.at (DescriptorPhysical.segOrig mid1.seg) mid1.keep
    have at1 : SlotModel.FsRun.Pipe2.AtAccess i (view c1) :=
      ⟨m1.pc.trans fy.pc,(yr 4 (by decide)).trans fy.sp,
        (yr 7 (by decide)).trans (fy.arg.trans ctx.proc),(yr 2 (by decide)).trans fy.len,
        (yr 1 (by decide)).trans fy.mode,io1.data⟩
    exact ProcessSwitch.Fd.PipeCreation.pipe2Access ctx tabA hU mid1 at1 ((yr 5 (by decide)).trans fy.bp)
      ((yr 3 (by decide)).trans fy.array)
      ((yr 14 (by decide)).trans (fy.proc.trans (ctx.proc.trans (SlotModel.FsRun.Pipe2.proc_eq i).symm)))
  · have cert := PF.flagsBad ctx.pc ctx.sp ctx.ret good
    refine ⟨4,(followAll i (U := U) (b := b) (l := l) ctx.he ctx.rd ctx.kc mt cert).weaken ?_⟩
    rintro l1 c ⟨seg1,y,⟨py,sy,ay,ky,ry⟩,m1⟩
    have yr (t : Nat) (ht : t < 32) : (view c).regs[t] = y.regs[t] := by rw [m1.regs]
    have same : Frame Inputs x.ram y.ram := by rw [ry]; exact Frame.refl _
    have keepC : Frame (Pipe2Keep i) h.cpu.external c.cpu.external :=
      (entryK.trans (same.mono fun _ hq => hq.1)).trans (m1.mem.mono fun _ hq => hq.1)
    have recC : Frame FsRun.Records h.cpu.external c.cpu.external :=
      (entryR.trans (same.mono fun _ hq => FsRun.Records.input hq)).trans
        (m1.mem.mono fun _ hq => FsRun.Records.input hq)
    refine ⟨seg1,m1.pc.trans py,(yr 4 (by decide)).trans sy,
      (yr 3 (by decide)).trans (ky 3 (by decide) (by decide)),
      (yr 15 (by decide)).trans (ky 15 (by decide) (by decide)),keepC,fun rt => rt.frame recC,
      .inl ((yr 0 (by decide)).trans ay),
      .inl (FsRun.TableBytes.channels (recC.mono fun _ => FsRun.TableBytes.records))⟩

end Kernel.Proofs.Direct.ProcessSwitch.Fd.PipeCreation

namespace Kernel.Proofs.Direct.ProcessSwitch.Fd.PipeCreation
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits Leaf)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRecovery.Close (UsedAt)
open SlotModel.FsRun.FamilyFiles.FstatVisit (entryPlanKeep)
open SlotModel.VisitDescriptor (routedDesc)
open RunGuardCold.Fresh

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c : PlatformState} {j l n t : Nat} {i : Fin 16} {ip : Addr}
  {U : Fin 4 → Prop} {x : View}

private theorem issueFrame (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (arr : ProcessFiles.Arrived w e sig b j i ip 27 l h)
    (mt : Matches x (view h)) (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 27)
    (keep : Frame (Pipe2Keep i) h.cpu.external c.cpu.external)
    (body : Span e sig (Tick h x.regs[6] i U w e sig b) l h t c) :
    ProcessView.Frame i (traceWith e sig b j) c (ProcessView.output (traceWith e sig b j) i) := by
  have tree := entry.src.user.cpu.ready.slot.focus.tree
  have pre := arr.pathTables (a := h) (.refl _)
  have tables := pre.trans (keep.mono fun _ hp => boot_keep (UserState.PageReads.slot hp).1)
  have slots := arr.pathSlots entry call (.zero l h)
  have bytes := body.fold (fun _ z => Frame (Outside h i x.regs[6]) h.cpu.external z.cpu.external)
    (.refl _) fun _ _ _ _ prev _ hit => prev.trans hit.2
  refine ⟨tables,fun _ _ _ => ProcessPipeCall.addressKeep tree tables,?_⟩
  intro p slot miss
  refine (bytes p ⟨slot,?_⟩).trans (slots p slot)
  rintro ⟨d,hd,hit⟩
  apply miss
  unfold ProcessView.output
  rw [nr]
  have dest := arr.scalar.fd
  rw [mt.regs] at dest
  rw [dest] at hit
  exact ⟨d,hd,(ProcessPipeCall.addressKeep tree pre).mpr hit⟩

theorem atReturn (boot : Booted pin w e b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (call : ProcessView.Call pin (Kernel.Spec.Execution.traceWith e sig b) i j)
    (num : ProcessView.nr (Kernel.Spec.Execution.traceWith e sig b) j = 27) :
    let s := Kernel.Spec.Execution.traceWith e sig b
    ProcessView.Frame i (s j) (s l) (ProcessView.output (s j) i) := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have checked := sim.covered.mp cov
  have actual := sim.state (cov.mono (Nat.le_of_lt next.order))
  unfold ProcessView.nr at num
  rw [actual] at num
  have nr : regRax (traceWith e sig b j).cpu = 27 := BitVec.eq_of_toNat_eq num
  have user := (ProcessBoundary.visit boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  obtain ⟨original,n,ip,issued⟩ := ProcessBoundary.issued boot (cov.mono next.order) call
  have call := issued
  have entry := handlerEntry original
  have src := entry.src
  have hw : valid w := entry.here.boot.1
  have he := call.env
  obtain ⟨_,plan1⟩ := entryPlanKeep (cost := 183) entry call fun o => routedDesc o (.inl nr)
  obtain ⟨u,h,ju,ul,_,atH,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd0,mt⟩ :=
    byUser plan1 (fun s => (SlotModel.FsRun.FamilyFiles.FstatVisit.ordinaryCpu hw s.2).priv)
      rfl entry.here.covered next.order user
  have hd : SlotModel.SysTransition.Handler y 27 0x200cae x := by
    rw [nr] at hd0
    exact hd0
  have frAH : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k a u h :=
    hist.map fun _ _ _ _ _ s => s.1.kernel
  have res0 := src.resources
  have start := BootLayout.resourceIssued res0.io res0.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨ioH,dmaH⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2 steps
  have bootAH : Frame BootPT.area a.cpu.external h.cpu.external :=
    frAH.mono fun q hq => ⟨Direct.Inputs.tables hq,by
      have rg := hq
      unfold BootPT.area at rg
      unfold SlotModel.SysTransition.OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Window
      rw [Kernel.Proofs.Direct.Schedule.procTF_nat]
      omega⟩
  have sp : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have ctx : Pipe2Ctx w e i a h x := by
    refine ⟨hw,he,rd,kc,ioH,dmaH,ent.selected.image,bootAH,?_,
      hm,mt,hd.pc,sp,?_,
      (hd.keep 7 (by decide) (by decide)).trans fresh.proc⟩
    · intro zero v act
      rw [kp.root,ent.selected.root,Kernel.Proofs.Direct.Schedule.active_slot] at act
      rw [← Option.some.inj act]
      exact zero
    · have wd := hd.word
      rw [sp] at wd
      exact wd
  have tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external :=
    frAH.mono fun _ hp => ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
      Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩
  have pipeJ (r : Nat) (small : r < 4) :
      ramReadU32 a.cpu.external (Transport.pipeAddr FsRun.lm r) =
        ramReadU32 (traceWith e sig b j).cpu.external (Transport.pipeAddr FsRun.lm r) := by
    have area := FsRun.TableBytes.pipe ⟨r,by omega⟩
    exact LoaderSpan.word32 ent.frame _
      (fun t ht => FsRun.Records.input (FsRun.TableBytes.records (area.byte t (by omega))))
  have hU : ∀ r, Pipe2Used e sig b j r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r := by
    intro r hr
    unfold SlotModel.FsRecovery.Close.UsedAt
    rw [pipeJ r.val r.isLt]
    exact hr
  have hU' : ∀ r (small : r < 4), ramReadU32 a.cpu.external (Transport.pipeAddr FsRun.lm r) = 1 →
      Pipe2Used e sig b j ⟨r,small⟩ := by
    intro r small hr
    unfold Pipe2Used SlotModel.FsRecovery.Close.UsedAt
    rw [← pipeJ r small]
    exact hr
  have rtA : FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rth : FsRun.RuntimeTables w h.cpu.external :=
    rtA.fields (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have sameAH : FsRun.SameChannels a.cpu.external h.cpu.external := FsRun.TableBytes.channels tabA
  obtain ⟨mb,planb⟩ := ProcessSwitch.Fd.PipeCreation.pipe2Body (U := Pipe2Used e sig b j) (b := b)
    (l := u) (sig := sig) ctx tabA hU
  obtain ⟨t,c,ut,tl,body,atC,dW⟩ := byUser planb
    (fun s => (s.1.wide.lite hw).2.2.2.priv) atH (checked.mono ul) ul user
  have arr : ProcessFiles.Arrived w e sig b j i ip 27 u h :=
    ⟨k,a,pre,ent,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩
  have frame := issueFrame original call arr mt num dW.keep body
  have d := DescriptorPhysical.doneOrig dW
  have keepAC : Frame (FreshKeepW i) a.cpu.external c.cpu.external :=
    (frAH.mono fun _ hq => ⟨hq.1.1,hq.1.2.1⟩).trans (d.keep.mono fun _ hq => ⟨hq.1.1,by
      rcases hq.1.2.2 with low | drv | pt
      · exact .inl low
      · exact .inr (.inl drv)
      · exact .inr (.inr (.inl pt)),hq.2⟩)
  have tab : FsRun.SameChannels a.cpu.external c.cpu.external ∨
      SlotModel.FsRun.Pipe2.Made i a.cpu.external c.cpu.external := by
    rcases d.tab with same | made
    · exact .inl (sameAH.trans same)
    · exact .inr (made.back tabA)
  have path2 : Span e sig (Pipe2Tick (Pipe2Used e sig b j) w e sig b) k a t c :=
    (hist.map fun _ _ _ _ _ s => Or.inl (Or.inr (Or.inl s))).trans
      (body.map fun _ _ _ _ _ s => s.1.1)
  have chan := pipe2ChannelsAt src call pre ent path2 hU' keepAC rtA (d.files rth) tab
  have rp := finishAtW src call pre ent hist rd kp dk fresh hd mt (d.endAt mt) chan
    (pipe2FixedAt src call pre ent path2 hU' rtA (d.files rth) tab nr)
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have ans := DescriptorPhysical.answerPhysF (cost := 1) he entry.here src chk call rp
    (by omega) (Pipe2Rax.notBlock d.rax)
  obtain ⟨m,dest,tm,ml,reply,_,⟨pick,res⟩,_,kept,_⟩ := byUser ans
    (fun s => (Leaf.checked (b := b) hw s).2.priv) atC (checked.mono tl) tl user
  have ready := pick.ready (R := Assembly.Slice.UserResources w) (by decide) res
  have pages : Frame BootPT.area (traceWith e sig b j).cpu.external c.cpu.external :=
    (ent.frame.mono fun _ hp => Inputs.tables hp).trans (FreshKeepW.tables keepAC)
  have reads := kernelReads hw (reply.map fun _ _ _ _ _ s => s.1.1.kernel)
    (fun p hp => (FreshKeepW.tables kept p hp).trans (pages p hp).symm) i
  subst c
  have wait := Waiting.answerReady (t := t) issued.start pick.post.answer ready reads
  obtain ⟨_,returns,_⟩ := Harness.Proofs.Headline.closeLaunchAtBoot
  have tail : ProcessSwitch.AnswerReturns w e sig b := @returns w e sig b
  obtain ⟨_,land,reads,_⟩ := tail wait ready (by omega) ml cov next
  have post := land.unchanged sim tl reads
  rw [sim.state (cov.mono tl)] at post
  change ProcessView.Frame i (Kernel.Spec.Execution.traceWith e sig b j)
    (Kernel.Spec.Execution.traceWith e sig b l)
    (ProcessView.output (Kernel.Spec.Execution.traceWith e sig b j) i)
  rw [actual]
  exact ProcessSwitch.afterCopy frame post

end Kernel.Proofs.Direct.ProcessSwitch.Fd.PipeCreation

namespace Harness.Proofs.ProcessWorkspace.StartView
open Harness.Spec.Runtime JobChannel.HTTPS.Agent Kernel.Spec.Guarantees Kernel.Proofs.Direct

theorem nonFilePipeCreationFrame :
    AfterStart fun r k n =>
      ∀ i j l, k ≤ j → l ≤ k+n → ProcessView.Next r.state i j l →
        ProcessView.Call large r.state i j → ProcessView.Registers r.state j l →
        ¬ ProcessView.Files.Number (r.state j) i → ProcessView.nr r.state j = 27 →
        ProcessView.Frame i (r.state j) (r.state l) (ProcessView.output (r.state j) i) := by
  intro r _ _ k n _ cov i j l _ hi next call _ _ nr
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have issued : ProcessView.Call pin r.state i j := by
    rw [pin_eq_pinned]
    exact call
  exact ProcessSwitch.Fd.PipeCreation.atReturn boot (cov.mono hi) next issued nr

end Harness.Proofs.ProcessWorkspace.StartView
