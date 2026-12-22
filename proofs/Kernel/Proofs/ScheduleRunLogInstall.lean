import Kernel.Proofs.ScheduleRunLogPublish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {i : Fin 16} {v ip sp pc : Addr} {x y : View} {gs : Bool} {pid : BitVec 32}

theorem start_owner_logged (env : EnvValid c6iMetalLayout e) (h : Ready w e b) (s : KernelState b)
    (loc : LoadSite i b) (dst : LoadTarget i v b.cpu.external) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) 7 k b
      (fun _ c => AtRoot w e i v b c ∧ FxState.ValidMXCSR c.cpu.MXCSR) := by
  refine (start_fp_detail_logged (i := i) (k := k) env h s loc.pc loc.src loc.sp loc.word dst.image).bind (m := 5) ?_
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
  apply (start_root_call_detail_logged (sig := sig) (k := j) env fp.ready fp.kernel fp.pc fp.sp
    (loc.saved.afterRet fp.keep) diff pml4).history.weaken
  rintro _ c ⟨path,_,hc,sc,kc,dc,call⟩
  have frame : Frame InstallBytes b.cpu.external c.cpu.external :=
    (fr.mono fun _ hp => hp.input).trans
      (call.frame.mono fun _ hp => ⟨hp.input,hp.2,hp.1.2.1⟩)
  refine ⟨?_,Logged.mxcsr path fp.valid⟩
  exact ⟨hc,sc,fp.kept.trans kc,fp.data.trans dc,call.pc,call.sp,call.src,call.word,
    call.saved,call.owned,(frame.load (n := 64)
      (InstallBytes.field i (off := 736) (by decide))).trans dst.fs,frame⟩

theorem finish_load_logged (env : EnvValid c6iMetalLayout e) (r : AtRoot w e i v b a)
    (dst : LoadTarget i v b.cpu.external) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) 20 k a
      (fun _ c => Loaded w e i v b c) := by
  have area : Inside Inputs a.cpu.GPR[4] 8 := by rw [r.sp]; direct_bounds
  have word : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x201fad := by rw [r.sp,r.word]
  refine (start_switch_detail_logged (i := some i) (k := k) env r.ready r.kernel r.pc r.src
    (dst.tables.kept r.kept) area word (by decide)).bind (m := 18) ?_
  intro j x sw
  have sp : x.cpu.GPR[4] = 0x123ff20 := by rw [sw.sp,r.sp]; rfl
  have old : owner x.cpu.external = (slotNum i).setWidth 32 :=
    (sw.frame.load (n := 32) (fpuOwner.mono fun _ hp => hp.input)).trans r.owned
  have fs := (sw.frame.load (n := 64) ((InstallBytes.field i (off := 736) (len := 8)
    (by decide)).mono fun _ hp => hp.input)).trans r.fs
  apply (start_publish_logged (sig := sig) (k := j) env sw.ready sw.kernel sw.pc sp
    (r.saved.afterRet sw.keep) old fs dst.low).weaken
  intro _ c done
  refine ⟨done.ready,done.kernel,done.atRestore,done.kept.root.trans sw.selected,
    fun sys => (sw.system (sys.transfer r.kept.regs)).transfer done.kept.regs,
    done.debugctl.trans (r.data.trans sw.data).debugctl,?_,done.ordinary,done.fs,done.gs⟩
  exact r.frame.trans ((sw.frame.mono fun _ hp => hp.input).trans
    (done.frame.mono fun _ hp => hp.1))

theorem install_slot_logged (env : EnvValid c6iMetalLayout e) (h : Ready w e b) (s : KernelState b)
    (loc : LoadSite i b) (dst : LoadTarget i v b.cpu.external) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) 27 k b
      (fun _ c => Loaded w e i v b c ∧ FxState.ValidMXCSR c.cpu.MXCSR) := by
  refine (start_owner_logged (k := k) env h s loc dst).bind (m := 20) ?_
  rintro j a ⟨r,mx⟩
  apply (finish_load_logged (sig := sig) (k := j) env r dst).history.weaken
  rintro _ c ⟨path,_,done⟩
  exact ⟨done,Logged.mxcsr path mx⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
