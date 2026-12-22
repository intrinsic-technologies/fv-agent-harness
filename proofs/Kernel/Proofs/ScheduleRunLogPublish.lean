import Kernel.Proofs.ScheduleRunLogSegments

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

theorem owner_root_call_logged (pc : x.pc = 0x201f90) (sp : x.regs[4] = 0x123ff20)
    (saved : Locals i x.regs) (ne : current x.ram ≠ (slotNum i).setWidth 32)
    (read : memLoad x.ram (fieldAddr i 728) 64 = c6iMetalLayout.slotPml4 i) :
    Registry.PC.Journal.Cert 5 x
      (AtCall i (setOwner x.ram i) 0x2074ec 0x201fad (c6iMetalLayout.slotPml4 i)) := by
  have diff : current (setOwner x.ram i) ≠ (slotNum i).setWidth 32 := by
    unfold current setOwner
    rw [read_past _ _ _ _ _ (by decide)]
    exact ne
  have field : memLoad (setOwner x.ram i) (fieldAddr i 728) 64 = c6iMetalLayout.slotPml4 i := by
    unfold setOwner
    refine (read_past _ _ _ _ _ ?_).trans read
    unfold Separate
    rw [field_nat i (off := 728) (by decide)]
    simp only [BitVec.reduceToNat]
    omega
  apply Registry.PC.Journal.Cert.bind (m := 4)
    (Registry.PC.Journal.Checked.SlotModel.Schedule.write_owner pc sp saved)
  intro a ha
  apply Registry.PC.Journal.Cert.bind (m := 2)
    (Registry.PC.Journal.Checked.SlotModel.Schedule.test_current ha)
  intro u hu
  exact Registry.PC.Journal.Checked.SlotModel.Schedule.root_call hu diff field

variable [Kernel.Proofs.NetworkConfig]

theorem start_root_call_detail_logged (env : EnvValid c6iMetalLayout e)
    (h : Ready w e b) (s : KernelState b)
    (pc : b.cpu.RIP = 0x201f90) (sp : b.cpu.GPR[4] = 0x123ff20)
    (saved : Locals i b.cpu.GPR) (ne : current b.cpu.external ≠ (slotNum i).setWidth 32)
    (read : memLoad b.cpu.external (fieldAddr i 728) 64 = c6iMetalLayout.slotPml4 i) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) 5 k b
      (fun _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        RootCall i (view b) (view c)) := by
  have cert := owner_root_call_logged (x := view b) pc sp saved ne read
  apply (start_block_logged (Logged.follow (i := k) (kernelHandler env) h s cert (.refl _))).weaken
  rintro _ c ⟨hc,sc,keep,data,_,call,mt⟩
  exact ⟨hc,sc,keep,data,root_call_view call mt⟩

theorem start_segment_call_logged (env : EnvValid c6iMetalLayout e)
    (h : Ready w e b) (s : KernelState b)
    (pc : b.cpu.RIP = 0x201fad) (sp : b.cpu.GPR[4] = 0x123ff20)
    (saved : Locals i b.cpu.GPR) (fs : memLoad b.cpu.external (fieldAddr i 736) 64 = v)
    (low : v.toNat < 2^47) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) 17 k b
      (fun _ c => PreparedSegments w e i v b c) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.Schedule.segments_call (x := view b) pc sp saved fs
  refine (start_block_logged (Logged.follow (i := k) (kernelHandler env)
    h s cert (.refl _))).bind (m := 15) ?_
  rintro j a ⟨ha,sa,ka,da,y,call,mt⟩
  have pos : a.cpu.GPR[4] = 0x123ff18 := (congrArg (·[4]) mt.regs).trans call.sp
  have arg : a.cpu.GPR[7] = v := (congrArg (·[7]) mt.regs).trans call.src
  have rd : Inside Inputs 0x123ff18 8 := by direct_bounds
  have word := (mt.mem.load (n := 64) rd).trans call.word
  have regs : a.cpu.GPR = y.regs := mt.regs
  have locals : Locals i a.cpu.GPR := regs.symm ▸ call.saved
  apply (start_segments_logged (sig := sig) (k := j) env ha sa (mt.pc.trans call.pc)
    (by rw [arg]; exact low) pos word).weaken
  intro _ c back
  refine ⟨back.ready,back.kernel,ka.trans back.kept,back.debugctl.trans da.debugctl,
    back.pc,back.sp,locals.afterSegments back,?_,back.ordinary,back.fs.trans (by rw [arg]),back.gs⟩
  exact (call.frame.mono fun _ hp => hp.2.1).trans
    ((mt.mem.trans back.frame).mono fun _ hp => hp.1)

theorem start_publish_logged (env : EnvValid c6iMetalLayout e)
    (h : Ready w e b) (s : KernelState b)
    (pc : b.cpu.RIP = 0x201fad) (sp : b.cpu.GPR[4] = 0x123ff20)
    (saved : Locals i b.cpu.GPR) (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (fs : memLoad b.cpu.external (fieldAddr i 736) 64 = v) (low : v.toNat < 2^47) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) 18 k b
      (fun _ c => Published w e i v b c) := by
  refine (start_segment_call_logged (k := k) env h s pc sp saved fs low).bind (m := 1) ?_
  intro j a p
  have old : owner a.cpu.external = (slotNum i).setWidth 32 :=
    (p.frame.load (n := 32) publish_owner).trans owned
  have cert := Registry.PC.Journal.Checked.SlotModel.Schedule.write_current (x := view a) p.pc p.sp p.saved old
  apply (start_block_logged (Logged.follow (i := j) (kernelHandler env)
    p.ready p.kernel cert (.refl _))).weaken
  rintro _ c ⟨hc,sc,kc,dc,y,q,mt⟩
  exact ⟨hc,sc,p.kept.trans kc,dc.debugctl.trans p.debugctl,q.matched mt,
    p.frame.trans (publish_frame q mt),p.ordinary.transfer dc.ds dc.es dc.fs dc.gs,
    by rw [dc.fs]; exact p.fs,by rw [dc.gs]; exact p.gs⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
