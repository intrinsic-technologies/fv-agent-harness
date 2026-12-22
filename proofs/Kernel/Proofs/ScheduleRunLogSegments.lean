import Kernel.Proofs.ScheduleRunJournalFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {i : Fin 16} {v ip sp pc : Addr} {x y : View} {gs : Bool} {pid : BitVec 32}

theorem start_zero_logged (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (ip : b.cpu.RIP = 0x2074fa) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) 1 k b
      (fun _ c => RegisterSetup w e b c ∧ c.cpu.RIP = 0x2074fc ∧ c.cpu.GPR[0] = 0) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.Schedule.zero_ax (x := view b) ip
  apply (start_block_logged (Logged.follow (i := k) (SlotModel.kernelHandler env)
    h s cert (.refl _))).weaken
  rintro _ c ⟨hc,sc,kept,data,y,⟨loc,ax,regs,ram⟩,mt⟩
  have mem := mt.mem
  rw [ram] at mem
  have eq : c.cpu.GPR = y.regs := mt.regs
  refine ⟨⟨hc,sc,kept,data,?_,mem⟩,mt.pc.trans loc,by rw [eq,ax]⟩
  rw [eq]
  exact regs.mono (by simp)

theorem start_args_logged (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (site : BaseSite pc gs v) (low : v.toNat < 2^47)
    (cert : Registry.PC.Journal.Cert n (view b) (BaseArgs (view b) pc gs v)) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) n k b
      (fun _ c => RegisterSetup w e b c ∧ c.cpu.RIP = pc ∧ BaseAt c gs v) := by
  apply (start_block_logged (Logged.follow (i := k) (SlotModel.kernelHandler env)
    h s cert (.refl _))).weaken
  rintro _ c ⟨hc,sc,kept,data,y,p,mt⟩
  have mem := mt.mem
  rw [p.mem] at mem
  have eq : c.cpu.GPR = y.regs := mt.regs
  exact ⟨⟨hc,sc,kept,data,eq.symm ▸ p.keep,mem⟩,mt.pc.trans p.pc,p.at_site site low mt⟩

theorem start_fs_args_logged (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (ip : b.cpu.RIP = 0x207504) (low : b.cpu.GPR[7].toNat < 2^47) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) 4 k b
      (fun _ c => RegisterSetup w e b c ∧ c.cpu.RIP = 0x207512 ∧ BaseAt c false b.cpu.GPR[7]) :=
  start_args_logged env h s (.fs _) low (Registry.PC.Journal.Checked.SlotModel.Schedule.fs_args ip)

theorem start_gs_args_logged (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (ip : b.cpu.RIP = 0x207514) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) 3 k b
      (fun _ c => RegisterSetup w e b c ∧ c.cpu.RIP = 0x20751d ∧ BaseAt c true 0) :=
  start_args_logged env h s .gs (by decide) (Registry.PC.Journal.Checked.SlotModel.Schedule.gs_args ip)

theorem start_selectors_logged (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (ip : b.cpu.RIP = 0x2074fa) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) 5 k b
      (fun _ c => Selectors w e b c) := by
  refine (start_zero_logged (k := k) env h s ip).bind (m := 4) ?_
  rintro j a ⟨p,pc,ax⟩
  apply (start_nulls_logged (k := j) (sig := sig) env p.ready p.kernel pc ax).weaken
  intro _ c q
  exact ⟨p.block.trans q.toSetup.block,q.pc,q.ordinary,q.fs,q.gs⟩

theorem start_bases_logged (env : EnvValid c6iMetalLayout e) (p : Selectors w e b a)
    (low : b.cpu.GPR[7].toNat < 2^47) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) 9 k a
      (fun _ c => Bases w e b c) := by
  refine (start_fs_args_logged (k := k) env p.ready p.kernel p.pc
    (by rw [p.di]; exact low)).bind (m := 5) ?_
  rintro j x ⟨args,pc,loc⟩
  have ord : UserAccess.OrdinaryData x.cpu := p.ordinary.transfer args.data.ds args.data.es args.data.fs args.data.gs
  have fs : x.cpu.FS = mkNullSeg true := args.data.fs.trans p.fs
  refine (start_base_logged (k := j) env args.ready args.kernel loc ord fs).bind (m := 4) ?_
  intro l y wr
  have next : y.cpu.RIP = 0x207514 := by rw [wr.pc,pc]; rfl
  have gs : y.cpu.GS = mkNullSeg true := wr.gs.trans (args.data.gs.trans p.gs)
  have read : Get_Segment_Base y.cpu.FS = .ok b.cpu.GPR[7] := by
    have eq : y.cpu.FS = withBase x.cpu.FS a.cpu.GPR[7] := wr.fs
    rw [eq,fs,p.di]
    exact null_base _
  refine (start_gs_args_logged (k := l) env wr.ready wr.kernel next).bind (m := 1) ?_
  rintro n z ⟨prep,atGs,src⟩
  have data : UserAccess.OrdinaryData z.cpu := wr.data.transfer prep.data.ds prep.data.es prep.data.fs prep.data.gs
  have fresh := prep.data.gs.trans gs
  apply (start_base_logged (k := n) (sig := sig) env prep.ready prep.kernel src data fresh).weaken
  intro _ c done
  have pre := (p.toSegmentBlock.trans args.block).trans wr.toSetup.block
  refine ⟨(pre.trans prep.block).trans done.toSetup.block,?_,done.data,?_,?_⟩
  · rw [done.pc,atGs]; rfl
  · have eq : c.cpu.FS = z.cpu.FS := done.fs
    rw [eq,prep.data.fs]
    exact read
  · have eq : c.cpu.GS = withBase z.cpu.GS 0 := done.gs
    rw [eq,fresh]
    exact null_base _

theorem segment_ret_logged (env : EnvValid c6iMetalLayout e) (p : Bases w e b a)
    (sp : b.cpu.GPR[4] = 0x123ff18) (word : memLoad b.cpu.external 0x123ff18 64 = 0x201fba) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) 1 k a
      (fun _ c => SegmentReturn w e b c) := by
  have pos := (p.keep 4 (by decide) (by decide)).trans sp
  have stack : Inside Inputs 0x123ff18 8 := by direct_bounds
  have read : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x201fba := by
    rw [pos]
    exact (p.frame.load (n := 64) stack).trans word
  apply (start_ret_at (sig := sig) (k := k) StartLog.pause StartLog.ret env p.ready p.kernel ip20751f p.pc
    (by decide) (pos.symm ▸ stack) read (by decide)).weaken
  intro _ c back
  refine ⟨back.ready,back.kernel,p.kept.trans back.kept,back.data.debugctl.trans p.debugctl,
    back.pc,back.sp.trans (by rw [pos]; rfl),?_,
    p.frame.trans (back.stable.mono fun _ hp => Inputs.stable p.ready.world hp),
    p.ordinary.transfer back.data.ds back.data.es back.data.fs back.data.gs,?_,?_⟩
  · refine KeepsRegs.trans (p.keep.mono ?_) (back.keep.mono ?_)
    · simp
    · simp
  · rw [back.data.fs]; exact p.fs
  · rw [back.data.gs]; exact p.gs

theorem start_segments_logged (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (ip : b.cpu.RIP = 0x2074fa) (low : b.cpu.GPR[7].toNat < 2^47)
    (sp : b.cpu.GPR[4] = 0x123ff18) (word : memLoad b.cpu.external 0x123ff18 64 = 0x201fba) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) 15 k b
      (fun _ c => SegmentReturn w e b c) := by
  refine (start_selectors_logged (k := k) env h s ip).bind (m := 10) ?_
  intro j a p
  exact (start_bases_logged (k := j) env p low).bind (m := 1) fun q => segment_ret_logged env q sp word

end Kernel.Proofs.Direct.Schedule
