import Kernel.Proofs.NicBarNetIssue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepJoin.Seg (DataReg)
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {o : StepObs} {d : DataReg}

theorem start_null_audited (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (d : DataReg) (pc : b.cpu.RIP = nullPc d) (ax : b.cpu.GPR[0] = 0) :
    Resume.PlanCost e sig (NetRun.Audited (StartLog w e sig)) 1 k b
      (fun _ c => NullPost w e d b c) := by
  refine NetRun.VisitProof.start_issue_at StartLog.pause env h s (pc.symm ▸ (null_encoded d).1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    cases d <;> decide
  · rw [pc]
    cases d <;> decide
  intro j a ha sa keep data mt mx fr clear
  let z := raiseSignal (sig j) a
  letI : Bindings := bindAt e z
  have hz := ha.raise (sig j)
  have sz := sa.raise (sig j)
  have reg : z.cpu.GPR = b.cpu.GPR := (congrArg View.regs (view_raise (sig j) a)).trans mt.regs
  have loc : NullAt z d :=
    ⟨(congrArg View.pc (view_raise (sig j) a)).trans (mt.pc.trans pc),by rw [reg,ax],sz.data⟩
  have svc := loc.service hz clear
  have p := null_post sz hz clear loc svc
  have cpu := hz.cpuInput clear
  obtain ⟨check,ctl,carry⟩ := setup_control (sig := sig) (k := j) ha clear svc p.ready
    (null_effect cpu d).2.2.2.2.1 (by cases d <;> rfl) (by cases d <;> rfl)
    (loc.uniform cpu).1 (loc.reexec hz clear)
  have setup := Setup.prepend (sig j) p.toSetup keep data mt mx fr
  have atA : NullAt a d := ⟨mt.pc.trans pc,(congrArg (·[0]) mt.regs).trans ax,sa.data⟩
  exact ⟨_,_,svc.exactStep,⟨⟨check,.null ctl atA⟩,
    .write ctl (atA.pc.symm ▸ (null_encoded d).1) (p.mxcsr.trans (raise_mxcsr a (sig j)))⟩,
    ctl.frame.mono (fun _ hp => (Inputs.stable ha.world (NetRun.BudgetBytes.input hp)).2),
    p.transfer setup (data.trans (SlotModel.DataKept.raise a _)),carry⟩

theorem start_nulls_audited (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074fc) (ax : b.cpu.GPR[0] = 0) :
    Resume.PlanCost e sig (NetRun.Audited (StartLog w e sig)) 4 k b
      (fun _ c => Cleared w e b c) := by
  refine (start_null_audited (k := k) env h s .ds pc ax).bind (m := 3) ?_
  intro j x p
  refine (start_null_audited (k := j) env p.ready p.kernel .es p.pc (by rw [p.regs,ax])).bind (m := 2) ?_
  intro l y q
  refine (start_null_audited (k := l) env q.ready q.kernel .fs q.pc (by rw [q.regs,p.regs,ax])).bind
    (m := 1) ?_
  intro n z r
  refine (start_null_audited (k := n) (sig := sig) env r.ready r.kernel .gs r.pc
    (by rw [r.regs,q.regs,p.regs,ax])).weaken ?_
  intro _ c t
  have setup := ((p.toSetup.trans q.toSetup).trans r.toSetup).trans t.toSetup
  exact ⟨setup,t.pc,t.ds.trans (r.ds.trans (q.ds.trans p.ds)),
    t.es.trans (r.es.trans q.es),t.fs.trans r.fs,t.gs⟩

end Kernel.Proofs.Direct.Schedule

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {o : StepObs} {gs : Bool} {v : Addr} {s : BusCpu}

theorem start_base_audited (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b) (loc : BaseAt b gs v)
    (ord : UserAccess.OrdinaryData b.cpu)
    (target : (if gs then b.cpu.GS else b.cpu.FS) = mkNullSeg true) :
    Resume.PlanCost e sig (NetRun.Audited (StartLog w e sig)) 1 k b
      (fun _ c => BasePost w e gs v b c) := by
  refine NetRun.VisitProof.start_issue_at StartLog.pause env h s loc.site.encoded.1 ?_ ?_ ?_
  · unfold Registry.PC.skip
    have site := loc.site
    generalize b.cpu.RIP = ip at site ⊢
    cases site <;> decide
  · have site := loc.site
    generalize b.cpu.RIP = ip at site ⊢
    cases site <;> decide
  intro j a ha sa keep data mt mx fr clear
  let z := raiseSignal (sig j) a
  letI : Bindings := bindAt e z
  have hz := ha.raise (sig j)
  have sz := sa.raise (sig j)
  have rz : Matches (view a) (view z) := by
    unfold z
    rw [view_raise]
    exact .refl _
  have mz := mt.trans rz
  have same := data.trans (SlotModel.DataKept.raise a (sig j))
  have sel : (if gs then z.cpu.GS else z.cpu.FS) = mkNullSeg true := by
    rw [same.gs,same.fs]
    exact target
  have atZ := loc.transfer mz
  have svc := atZ.service hz clear
  have p := base_post sz hz clear (ord.transfer same.ds same.es same.fs same.gs) sel svc
  have cpu := hz.cpuInput clear
  obtain ⟨check,ctl,carry⟩ := setup_control (sig := sig) (k := j) ha clear svc p.ready
    (base_effect cpu gs v).2.2.2.2.1 (by cases gs <;> rfl) (by cases gs <;> rfl)
    (atZ.uniform cpu hz.vmx).1 (atZ.reexec hz clear)
  have setup := Setup.prepend (sig j) p.toSetup keep data mt mx fr
  exact ⟨_,_,svc.exactStep,⟨⟨check,.base ctl (loc.transfer mt)⟩,
    .write ctl (loc.transfer mt).site.encoded.1 (p.mxcsr.trans (raise_mxcsr a (sig j)))⟩,
    ctl.frame.mono (fun _ hp => (Inputs.stable ha.world (NetRun.BudgetBytes.input hp)).2),
    p.transfer setup same mz.pc,carry⟩

end Kernel.Proofs.Direct.Schedule

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {i : Fin 16} {v ip sp pc : Addr} {x y : View} {gs : Bool} {pid : BitVec 32}

theorem segment_ret_audited (env : EnvValid c6iMetalLayout e) (p : Bases w e b a)
    (sp : b.cpu.GPR[4] = 0x123ff18) (word : memLoad b.cpu.external 0x123ff18 64 = 0x201fba) :
    Resume.PlanCost e sig (NetRun.Audit e sig (StartDetail w e sig)) 1 k a
      (fun _ c => SegmentReturn w e b c) := by
  have pos := (p.keep 4 (by decide) (by decide)).trans sp
  have stack : Inside Inputs 0x123ff18 8 := by direct_bounds
  have read : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x201fba := by
    rw [pos]
    exact (p.frame.load (n := 64) stack).trans word
  apply (NetRun.VisitProof.start_ret_at (sig := sig) (k := k) StartLog.pause StartLog.ret env p.ready p.kernel ip20751f p.pc
    (by decide) (by decide) (pos.symm ▸ stack) read (by decide)).weaken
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

end Kernel.Proofs.Direct.Schedule

namespace Kernel.Proofs.Direct.Schedule.UserReturn
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {x : View} {i : Fin 16} {ip sp f : Addr} {m : Ram} {o : StepObs}

theorem enter_selected_audited (env : EnvValid c6iMetalLayout e)
    (sel : SlotModel.Selected w e i b) (ordinary : UserAccess.OrdinaryData b.cpu)
    (p : SlotModel.Schedule.Popped m x) (mt : Matches x (view b))
    (stack : UserStack x.ram ip sp (SysTransition.sanitize f)) (low : ip.toNat < 2^47) :
    Resume.PlanCost e sig (NetRun.Audited (Recorded e sig (IretCheck w e sig))) 1 k b
      (fun _ c => UserEntry w i x ip sp b c) := by
  have pc : b.cpu.RIP = 0x2071c6 := mt.pc.trans p.pc
  refine NetRun.VisitProof.start_issue_at (P := Recorded e sig (IretCheck w e sig))
    (fun p ctl => ⟨.inl p,.pause p ctl⟩) env sel.ready sel.kernel
    (pc.symm ▸ encoded.1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    decide
  · rw [pc]
    decide
  intro j a ha sa keep data ma mx fr clear
  have memory := SlotModel.memoryStable sel.ready.world sel.memory fr ha.backed
  have off : a.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0 := by rw [data.debugctl,sel.off]
  have pt : Frame BootPT.area b.cpu.external a.cpu.external :=
    ma.mem.mono fun _ hp => Inputs.tables hp
  have operands := AtIret.of_popped env ha sa clear p (mt.trans ma) stack low
  obtain ⟨c,o,edge,ctl,user,out,log,carry⟩ := handoff env ha sa clear (keep.root.trans sel.root)
    (sel.system.transfer keep.regs) (ha.image sel.image pt) memory off p (mt.trans ma) stack low
  have desc : Frame Descriptors.Area b.cpu.external a.cpu.external :=
    fr.mono fun _ hp => (Registry.slot_fixed sel.ready.world (.inl (.inr hp))).1
  have d := out.before data desc mx
  have loc : a.cpu.RIP = 0x2071c6 := ma.pc.trans pc
  exact ⟨c,o,edge,⟨.inr ⟨ctl,log,user.source.slot.user.cpl,_,_,_,operands⟩,
    .write ctl (loc.symm ▸ encoded.1) out.mxcsr⟩,
    ctl.frame.mono (fun _ hp => (Inputs.stable ha.world (NetRun.BudgetBytes.input hp)).2),
    ⟨user,d,user.ready d sel.kernel.data ordinary,ctl.support,fun h => clear (carry h),
      fr.trans (ctl.frame.mono fun _ hp => hp.2)⟩,carry⟩

end Kernel.Proofs.Direct.Schedule.UserReturn
