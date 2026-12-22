import Kernel.Proofs.ScheduleRunStartupFx
import Kernel.Proofs.ScheduleRunStartupPublish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat field_workspace)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i : Fin 16} {p v : Addr} {m n : Ram}

def InstallBytes (p : Addr) : Prop := PublishBytes p ∧ ¬ Window 0x20d1f8 4 p

omit [Kernel.Proofs.NetworkConfig] in
theorem InstallBytes.input (h : InstallBytes p) : Inputs p := h.1.1

omit [Kernel.Proofs.NetworkConfig] in
theorem InstallBytes.held (h : HeldBytes i p) : InstallBytes p := by
  refine ⟨PublishBytes.held h,?_⟩
  unfold HeldBytes BootPT.area Window at h
  rw [procTF_nat] at h
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem InstallBytes.field (i : Fin 16) {off len : Nat} (ok : off + len ≤ 912) :
    Inside InstallBytes (fieldAddr i off) len := by
  have area := field_workspace i ok
  refine ⟨area.1,area.2.1,fun q lo hi => ⟨⟨.inl (area.2.2 q lo hi),?_,?_⟩,?_⟩⟩
  all_goals
    rw [field_nat i (off := off) (by omega)] at lo hi
    unfold Window
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem InstallBytes.outer : Inside InstallBytes 0x123ff48 8 := by
  refine ⟨publish_outer.1,publish_outer.2.1,fun p lo hi => ⟨publish_outer.2.2 p lo hi,?_⟩⟩
  simp only [BitVec.reduceToNat] at lo hi
  unfold Window
  omega

structure LoadTarget (i : Fin 16) (v : Addr) (m : Ram) : Prop where
  image : FxState.ValidSlot m i
  tables : Installed m (some i)
  other : current m ≠ (slotNum i).setWidth 32
  pml4 : memLoad m (fieldAddr i 728) 64 = c6iMetalLayout.slotPml4 i
  fs : memLoad m (fieldAddr i 736) 64 = v
  low : v.toNat < 2^47

structure LoadSite (i : Fin 16) (b : PlatformState) : Prop where
  pc : b.cpu.RIP = 0x2074c0
  sp : b.cpu.GPR[4] = 0x123ff18
  src : b.cpu.GPR[7] = procAddr i
  saved : Locals i b.cpu.GPR
  word : memLoad b.cpu.external 0x123ff18 64 = 0x201f90

structure AtRoot (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (v : Addr)
    (b c : PlatformState) : Prop where
  ready : Ready w e c
  kernel : KernelState c
  kept : Kept b c
  data : DataKept b c
  pc : c.cpu.RIP = 0x2074ec
  sp : c.cpu.GPR[4] = 0x123ff18
  src : c.cpu.GPR[7] = c6iMetalLayout.slotPml4 i
  word : memLoad c.cpu.external 0x123ff18 64 = 0x201fad
  saved : Locals i c.cpu.GPR
  owned : owner c.cpu.external = (slotNum i).setWidth 32
  fs : memLoad c.cpu.external (fieldAddr i 736) 64 = v
  frame : Frame InstallBytes b.cpu.external c.cpu.external

theorem start_owner (env : EnvValid c6iMetalLayout e) (h : Ready w e b) (s : KernelState b)
    (loc : LoadSite i b) (dst : LoadTarget i v b.cpu.external) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 7 k b
      (fun _ c => AtRoot w e i v b c) := by
  refine (start_fp_detail (i := i) (k := k) env h s loc.pc loc.src loc.sp loc.word dst.image).bind (m := 5) ?_
  intro j a fp
  have fr : Frame Inputs b.cpu.external a.cpu.external :=
    fp.stable.mono fun _ hp => Inputs.stable h.world hp
  have diff : current a.cpu.external ≠ (slotNum i).setWidth 32 := by
    have rd : Inside Inputs 0x20d1f0 4 := currentSlot.mono fun _ hp => hp.input
    unfold current
    rw [fr.load (n := 32) rd]
    exact dst.other
  have pml4 := (fr.load (n := 64) ((InstallBytes.field i (off := 728) (len := 8)
    (by decide)).mono fun _ hp => hp.input)).trans dst.pml4
  apply (start_root_call_detail (sig := sig) (k := j) env fp.ready fp.kernel fp.pc fp.sp
    (loc.saved.afterRet fp.keep) diff pml4).weaken
  rintro _ c ⟨hc,sc,kc,dc,call⟩
  have frame : Frame InstallBytes b.cpu.external c.cpu.external :=
    (fr.mono fun _ hp => hp.input).trans
      (call.frame.mono fun _ hp => ⟨hp.input,hp.2,hp.1.2.1⟩)
  exact ⟨hc,sc,fp.kept.trans kc,fp.data.trans dc,call.pc,call.sp,call.src,call.word,
    call.saved,call.owned,(frame.load (n := 64)
      (InstallBytes.field i (off := 736) (by decide))).trans dst.fs,frame⟩

structure Loaded (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (v : Addr)
    (b c : PlatformState) : Prop where
  ready : Ready w e c
  kernel : KernelState c
  atRestore : AtRestore i c.cpu.external (view c)
  root : c.cpu.CR3 = c6iMetalLayout.slotPml4 i
  system : UserState.System b.cpu → UserState.System c.cpu
  debugctl : c.cpu.IA32_DEBUGCTL = b.cpu.IA32_DEBUGCTL
  frame : Frame InstallBytes b.cpu.external c.cpu.external
  ordinary : UserAccess.OrdinaryData c.cpu
  fs : Get_Segment_Base c.cpu.FS = .ok v
  gs : Get_Segment_Base c.cpu.GS = .ok 0

theorem finish_load (env : EnvValid c6iMetalLayout e) (r : AtRoot w e i v b a)
    (dst : LoadTarget i v b.cpu.external) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 20 k a
      (fun _ c => Loaded w e i v b c) := by
  have area : Inside Inputs a.cpu.GPR[4] 8 := by rw [r.sp]; direct_bounds
  have word : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x201fad := by rw [r.sp,r.word]
  refine (start_switch_detail (i := some i) (k := k) env r.ready r.kernel r.pc r.src
    (dst.tables.kept r.kept) area word (by decide)).bind (m := 18) ?_
  intro j x sw
  have sp : x.cpu.GPR[4] = 0x123ff20 := by rw [sw.sp,r.sp]; rfl
  have old : owner x.cpu.external = (slotNum i).setWidth 32 :=
    (sw.frame.load (n := 32) (fpuOwner.mono fun _ hp => hp.input)).trans r.owned
  have fs := (sw.frame.load (n := 64) ((InstallBytes.field i (off := 736) (len := 8)
    (by decide)).mono fun _ hp => hp.input)).trans r.fs
  apply (start_publish (sig := sig) (k := j) env sw.ready sw.kernel sw.pc sp
    (r.saved.afterRet sw.keep) old fs dst.low).weaken
  intro _ c done
  refine ⟨done.ready,done.kernel,done.atRestore,done.kept.root.trans sw.selected,
    fun sys => (sw.system (sys.transfer r.kept.regs)).transfer done.kept.regs,
    done.debugctl.trans (r.data.trans sw.data).debugctl,?_,done.ordinary,done.fs,done.gs⟩
  exact r.frame.trans ((sw.frame.mono fun _ hp => hp.input).trans
    (done.frame.mono fun _ hp => hp.1))

theorem install_slot (env : EnvValid c6iMetalLayout e) (h : Ready w e b) (s : KernelState b)
    (loc : LoadSite i b) (dst : LoadTarget i v b.cpu.external) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 27 k b
      (fun _ c => Loaded w e i v b c) :=
  (start_owner (k := k) env h s loc dst).bind (m := 20) fun r => finish_load env r dst

end Kernel.Proofs.Direct.SlotModel.Schedule
