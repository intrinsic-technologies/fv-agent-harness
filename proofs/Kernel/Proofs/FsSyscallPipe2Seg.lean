import Kernel.Proofs.NicAdminGetcwdSegTrap
import Kernel.Proofs.RunGuardFreshWide
import Kernel.Proofs.FsSyscallReleaseAvoid
import Kernel.Proofs.FsSyscallAvoidFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.FsRecovery.Close (ReleaseP ReleaseAll UsedBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c d : PlatformState} {l l1 l2 t : Nat} {i : Fin 16} {U : Fin 4 → Prop} {o : StepObs}

def Pipe2Tick (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check :=
  fun t x y o => Tick w e sig b t x y o ∨ Registry.PC.Avoid.Step (ReleaseP U) w e sig t x y o

theorem Pipe2Tick.wide (s : Pipe2Tick U w e sig b t h c o) : WideTick w e sig b t h c o := by
  rcases s with s | s
  · exact .inl s
  · exact .inr ⟨U,s⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem pipe2_used_inside (r : Fin 4) (hr : U r) :
    Inside (UsedBytes U) (Transport.pipeAddr FsRun.lm r.val) 4 := by
  have e := FsRun.pipe_nat (p := r.val) (by omega)
  have hr4 := r.isLt
  unfold Inside
  rw [e]
  exact ⟨by omega,by omega,fun _ lo hi => ⟨r,hr,.inl (by unfold Window; omega)⟩⟩

theorem Pipe2Tick.used (hw : valid w) (s : Pipe2Tick U w e sig b t h c o) (r : Fin 4) (hr : U r) :
    ramReadU32 c.cpu.external (Transport.pipeAddr FsRun.lm r.val) =
      ramReadU32 h.cpu.external (Transport.pipeAddr FsRun.lm r.val) := by
  rcases s with s | s
  · exact (s.park hw).2.2.2.2.2.used r
  · have area := pipe2_used_inside r hr
    exact LoaderSpan.word32 (s.1.frame.mono fun _ hp => .inr hp) _ (fun j hj => area.byte j hj)

theorem Pipe2Tick.skip (hw : valid w) (s : Pipe2Tick U w e sig b t h c o) :
    h.cpu.RIP ≠ FsRun.lm.execCloexecPc := by
  rcases s with s | s
  · exact (s.park hw).2.2.2.2.2.skip
  · exact s.2

theorem pipe2StepAll (s : Registry.PC.Avoid.Step ReleaseAll w e sig t h c o) :
    Registry.PC.Avoid.Step (ReleaseP U) w e sig t h c o :=
  ⟨s.1.mono fun _ hp => ReleaseAll.of hp,s.2⟩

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

theorem Pipe2Seg.trans (s : Pipe2Seg U w e sig b l h l1 c) (t : Pipe2Seg U w e sig b l1 c l2 d) :
    Pipe2Seg U w e sig b l h l2 d :=
  ⟨s.body.trans t.body,t.ready,t.kernel,s.kept.trans t.kept,s.data.trans t.data,
    fun p hp => t.backing p (s.backing p hp),s.tables.trans t.tables,
    fun old => t.memory (s.memory old),fun old => t.prior (s.prior old),
    fun v => t.mx (s.mx v)⟩

theorem Pipe2Seg.ofSeg (s : SegEnd w e sig b l h l2 c) : Pipe2Seg U w e sig b l h l2 c :=
  ⟨s.body.map fun _ _ _ _ _ t => .inl t,s.ready,s.kernel,s.kept,s.data,s.backing,s.tables,
    s.memory,s.prior,s.mx⟩

theorem Pipe2Seg.ofRelease
    (hist : Span e sig (Registry.PC.Avoid.Step (ReleaseP U) w e sig) l h l2 c)
    (start : SlotModel.Ready w e h) (finish : SlotModel.Ready w e c)
    (kc : SlotModel.KernelState c) (kp : SlotModel.Kept h c) (dk : SlotModel.DataKept h c) :
    Pipe2Seg U w e sig b l h l2 c := by
  have steps : Span e sig (SlotModel.KernelChecked w e sig) l h l2 c :=
    hist.map fun _ _ _ _ _ s => s.1.kernel
  have mxC : c.cpu.MXCSR = h.cpu.MXCSR :=
    hist.fold (fun _ z => z.cpu.MXCSR = h.cpu.MXCSR) rfl fun _ _ _ _ prev _ s => s.1.mxcsr.trans prev
  have back : Direct.HighCert.Backing h.cpu.external c.cpu.external :=
    hist.fold (fun _ z => Direct.HighCert.Backing h.cpu.external z.cpu.external) (fun _ hp => hp)
      fun _ _ _ _ prev edge s p hp =>
        SlotModel.HighCert.replayPresent edge s.1.kernel.replays p (prev p hp)
  exact ⟨hist.map fun _ _ _ _ _ s => .inr s,finish,kc,kp,dk,back,
    UserRun.TableFrame.block steps,
    fun old => SlotModel.KernelChecked.memory steps start finish kp old,
    fun old => old.block steps,fun v => by rw [mxC]; exact v⟩

theorem Pipe2Seg.follow {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : Registry.PC.Avoid.Cert (ReleaseP U) n x Q) :
    Resume.PlanCost e sig (Pipe2Tick U w e sig b) n l h (fun l2 c =>
      Pipe2Seg U w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := (Registry.PC.Avoid.follow (sig := sig) (i := l)
    (fun _ hp => SlotModel.FsRecovery.Close.ReleaseP.input hp) (SlotModel.kernelHandler he)
    rd kc cert mt).history
  refine (plan.map (Q := Pipe2Tick U w e sig b) fun _ _ _ _ _ s => .inr s).weaken ?_
  rintro l2 c ⟨span,_,rd2,kc2,kp2,dk2,_,y,hy,my⟩
  exact ⟨Pipe2Seg.ofRelease span rd rd2 kc2 kp2 dk2,y,hy,my⟩

theorem Pipe2Seg.followAll {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : Registry.PC.Avoid.Cert ReleaseAll n x Q) :
    Resume.PlanCost e sig (Pipe2Tick U w e sig b) n l h (fun l2 c =>
      Pipe2Seg U w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := (Registry.PC.Avoid.follow (sig := sig) (i := l)
    (fun _ hp => SlotModel.FsRecovery.Close.ReleaseP.input hp) (SlotModel.kernelHandler he)
    rd kc cert mt).history
  refine (plan.map (Q := Pipe2Tick U w e sig b) fun _ _ _ _ _ s => .inr (pipe2StepAll s)).weaken ?_
  rintro l2 c ⟨span,_,rd2,kc2,kp2,dk2,_,y,hy,my⟩
  exact ⟨Pipe2Seg.ofRelease (span.map fun _ _ _ _ _ s => pipe2StepAll s) rd rd2 kc2 kp2 dk2,y,hy,my⟩

theorem Pipe2Seg.widen {n : Nat} {R : Nat → PlatformState → Prop}
    (plan : Resume.PlanCost e sig (Tick w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧ R l2 c)) :
    Resume.PlanCost e sig (Pipe2Tick U w e sig b) n l h (fun l2 c => Pipe2Seg U w e sig b l h l2 c ∧ R l2 c) :=
  (plan.map (Q := Pipe2Tick U w e sig b) fun _ _ _ _ _ t => .inl t).weaken fun h =>
    ⟨Pipe2Seg.ofSeg h.1,h.2⟩

theorem EndAtW.ofSeg (s : Pipe2Seg U w e sig b l h l2 c)
    (pc : (view c).pc = 0x200cae) (sp : (view c).regs[4] = 0x123ff20)
    (bx : (view c).regs[3] = (view h).regs[3]) (r15 : (view c).regs[15] = (view h).regs[15])
    (keep : Frame (fun q => Inputs q ∧ BodyKeep q ∧ ¬ CallerPrivate i q) h.cpu.external c.cpu.external)
    (files : FsRun.RuntimeTables w h.cpu.external → FsRun.RuntimeTables w c.cpu.external) :
    EndAtW w e sig b i l h l2 c :=
  ⟨s.body.map fun _ _ _ _ _ t => t.wide,s.ready,s.kernel,s.kept,s.data,s.backing,s.tables,
    s.memory,s.prior,s.mx,pc,sp,bx,r15,keep,files⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh
