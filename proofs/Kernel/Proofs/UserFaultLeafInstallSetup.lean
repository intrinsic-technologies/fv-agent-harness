import Kernel.Proofs.UserFaultLeafInstallSteps

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.PrepJoin.Seg (DataReg)
open Kernel.Proofs.Direct.Schedule (NullAt BaseAt afterBase nullPc null_effect null_segments
  null_ready base_effect base_ready setup_control StartDetail Control controlImage fx_table_input
  based_segments withBase raise_mxcsr)
open Registry.PC.Journal (kept kept_input)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {a b c : PlatformState} {o : StepObs} {t : BusCpu} {base : PlatformState}

theorem nullTrapPhys (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (data : UserInstr.Segments b.cpu) {d : DataReg} (pc : b.cpu.RIP = nullPc d)
    (ax : b.cpu.GPR[0] = 0) :
    Resume.PlanCost e sig (RunGuardCold.FaultInstallTick w e sig) 1 k b (fun _ c => SegDone w e b c ∧
      c.cpu.DS = (d.setNull b.cpu).DS ∧ c.cpu.ES = (d.setNull b.cpu).ES ∧
      c.cpu.FS = (d.setNull b.cpu).FS ∧ c.cpu.GS = (d.setNull b.cpu).GS ∧
      UserInstr.Segments c.cpu ∧
      c.cpu.MXCSR = b.cpu.MXCSR) := by
  refine installPausesAt (Trap.handler he) h back seg
    (pc.symm ▸ (Schedule.null_encoded d).1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    cases d <;> decide
  · rw [pc]
    cases d <;> decide
  intro j a _ path ha ba sa keep dk cache mt hf clear
  let z := raiseSignal (sig j) a
  letI : Bindings := bindAt e z
  have hz := ha.raise (sig j)
  have rz := view_raise (sig j) a
  have zpc : z.cpu.RIP = b.cpu.RIP := (congrArg View.pc rz).trans mt.pc
  have zregs : z.cpu.GPR = b.cpu.GPR := (congrArg View.regs rz).trans mt.regs
  have zflags : z.cpu.RFLAGS = b.cpu.RFLAGS := (congrArg View.flags rz).trans mt.flags
  have dz : DataKept b z := dk.trans (DataKept.raise a (sig j))
  have zext : z.cpu.external = a.cpu.external := (raised_fields (sig j) a).2.2.2.2.1
  have loc : NullAt z d := ⟨zpc.trans pc,by rw [zregs,ax],dz.segments data⟩
  have svc := loc.service hz clear
  have cpu := hz.cpuInput clear
  have out := null_effect cpu d
  have post' := null_ready hz svc
  obtain ⟨check,ctl,carry⟩ := setup_control (sig := sig) (k := j) ha clear svc post'
    out.2.2.2.2.1 (by cases d <;> rfl) (by cases d <;> rfl) (loc.uniform cpu).1 (loc.reexec hz clear)
  have zback : UserRun.TrapBacked z.cpu.external := by rw [zext]; exact ba
  have post := SetupPost.serviced post' ha.world zback svc out.2.2.2.2.1 (by cases d <;> rfl)
    out.2.2.2.1 out.2.1 out.2.2.1
  have atA : NullAt a d :=
    ⟨mt.pc.trans pc,by rw [show a.cpu.GPR = b.cpu.GPR from mt.regs,ax],dk.segments data⟩
  have stableA : Frame (Resume.StableByte w) a.cpu.external
      (complete e z (d.result (input e z))).1.cpu.external := by
    have st := post.stable
    rw [zext] at st
    exact st
  have csA := post.cs.trans (raised_segments (sig j) a).1
  have ssA := post.ss.trans (raised_segments (sig j) a).2
  have eqc : fixedPart (complete e z (d.result (input e z))).1.cpu =
      fixedPart (controlImage z.cpu (d.result (input e z))) := by
    rw [svc.cpu]; cases d <;> rfl
  have segT := null_segments (s := input e z) ((dz.segments data).transfer rfl rfl rfl rfl) d
  refine ⟨_,_,svc.exactStep,⟨.inl ⟨⟨check,.null ctl atA⟩,clear⟩,
      stableA.mono fun _ hp => Inputs.stable ha.world (kept_input hp),
      RunMac.BeforeStore.high check.log fun p v mem => by rw [ctl.stores] at mem; cases mem⟩,
    .clean ha clear (by rw [show a.cpu.RIP = b.cpu.RIP from mt.pc, pc]; cases d <;> decide) stableA ctl.stores,
    ⟨⟨post',post.back,sa.transfer csA ssA,cache.trans (cachesOf csA ssA),
      keep.trans ((Kept.raise a (sig j)).trans post.kept),post.debugctl.trans dz.debugctl,
      post.regs.trans zregs,post.flags.trans zflags,hf.trans stableA,?_⟩,?_,?_,?_,?_,?_,?_⟩,carry⟩
  · exact (congrArg (·.RIP) svc.cpu).trans
      (out.1.trans (congrArg (fun p : Addr => p + 2) zpc))
  · refine (congrArg (·.DS) svc.cpu).trans (out.2.2.2.2.2.2.1.trans ?_)
    cases d <;> first | rfl | exact dz.ds
  · refine (congrArg (·.ES) svc.cpu).trans (out.2.2.2.2.2.2.2.1.trans ?_)
    cases d <;> first | rfl | exact dz.es
  · refine (congrArg (·.FS) svc.cpu).trans (out.2.2.2.2.2.2.2.2.1.trans ?_)
    cases d <;> first | rfl | exact dz.fs
  · refine (congrArg (·.GS) svc.cpu).trans (out.2.2.2.2.2.2.2.2.2.trans ?_)
    cases d <;> first | rfl | exact dz.gs
  · exact segT.transfer (congrArg (·.DS) eqc) (congrArg (·.ES) eqc) (congrArg (·.FS) eqc)
      (congrArg (·.GS) eqc)

  · have pm := Schedule.trap_pauses_mxcsr path
    have rm := raise_mxcsr a (sig j)
    refine (congrArg (·.MXCSR) svc.cpu).trans ?_
    cases d <;> exact rm.trans pm

theorem baseTrapPhys (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (data : UserInstr.Segments b.cpu) (ord : UserAccess.OrdinaryData b.cpu)
    {gs : Bool} {v : Addr} (loc : BaseAt b gs v)
    (target : (if gs then b.cpu.GS else b.cpu.FS) = mkNullSeg true) :
    Resume.PlanCost e sig (RunGuardCold.FaultInstallTick w e sig) 1 k b (fun _ c => SegDone w e b c ∧
      c.cpu.DS = b.cpu.DS ∧ c.cpu.ES = b.cpu.ES ∧
      c.cpu.FS = (if gs then b.cpu.FS else withBase b.cpu.FS v) ∧
      c.cpu.GS = (if gs then withBase b.cpu.GS v else b.cpu.GS) ∧
      UserInstr.Segments c.cpu ∧ UserAccess.OrdinaryData c.cpu ∧
      c.cpu.MXCSR = b.cpu.MXCSR) := by
  refine installPausesAt (Trap.handler he) h back seg loc.site.encoded.1 ?_ ?_ ?_
  · unfold Registry.PC.skip
    have site := loc.site
    generalize b.cpu.RIP = ip at site ⊢
    cases site <;> decide
  · have site := loc.site
    generalize b.cpu.RIP = ip at site ⊢
    cases site <;> decide
  intro j a _ path ha ba sa keep dk cache mt hf clear
  let z := raiseSignal (sig j) a
  letI : Bindings := bindAt e z
  have hz := ha.raise (sig j)
  have rz := view_raise (sig j) a
  have mz : Direct.Matches (view b) (view z) := by
    rw [rz]; exact mt.ordinary
  have zpc : z.cpu.RIP = b.cpu.RIP := (congrArg View.pc rz).trans mt.pc
  have zregs : z.cpu.GPR = b.cpu.GPR := (congrArg View.regs rz).trans mt.regs
  have zflags : z.cpu.RFLAGS = b.cpu.RFLAGS := (congrArg View.flags rz).trans mt.flags
  have dz : DataKept b z := dk.trans (DataKept.raise a (sig j))
  have zext : z.cpu.external = a.cpu.external := (raised_fields (sig j) a).2.2.2.2.1
  have atZ : BaseAt z gs v := loc.transfer mz
  have sel : (if gs then z.cpu.GS else z.cpu.FS) = mkNullSeg true := by
    rw [dz.gs,dz.fs]; exact target
  have svc := atZ.service hz clear
  have cpu := hz.cpuInput clear
  have out := base_effect cpu gs v
  have post' := base_ready hz svc
  obtain ⟨check,ctl,carry⟩ := setup_control (sig := sig) (k := j) ha clear svc post'
    out.2.2.2.2.1 (by cases gs <;> rfl) (by cases gs <;> rfl) (atZ.uniform cpu hz.vmx).1
    (atZ.reexec hz clear)
  have zback : UserRun.TrapBacked z.cpu.external := by rw [zext]; exact ba
  have post := SetupPost.serviced post' ha.world zback svc out.2.2.2.2.1 (by cases gs <;> rfl)
    out.2.2.2.1 out.2.1 out.2.2.1
  have stableA : Frame (Resume.StableByte w) a.cpu.external
      (complete e z (afterBase gs v (input e z))).1.cpu.external := by
    have st := post.stable
    rw [zext] at st
    exact st
  have csA := post.cs.trans (raised_segments (sig j) a).1
  have ssA := post.ss.trans (raised_segments (sig j) a).2
  have eqc : fixedPart (complete e z (afterBase gs v (input e z))).1.cpu =
      fixedPart (controlImage z.cpu (afterBase gs v (input e z))) := by
    rw [svc.cpu]; cases gs <;> rfl
  have segT := based_segments (s := input e z) (gs := gs)
    ((dz.segments data).transfer rfl rfl rfl rfl) sel v
  have ordT : UserAccess.OrdinaryData (input e z) := (dz.ordinary ord).transfer rfl rfl rfl rfl
  refine ⟨_,_,svc.exactStep,⟨.inl ⟨⟨check,.base ctl (loc.transfer mt.ordinary)⟩,clear⟩,
      stableA.mono fun _ hp => Inputs.stable ha.world (kept_input hp),
      RunMac.BeforeStore.high check.log fun p v mem => by rw [ctl.stores] at mem; cases mem⟩,
    .clean ha clear (by
      rw [show a.cpu.RIP = b.cpu.RIP from mt.pc]
      have site := loc.site
      generalize b.cpu.RIP = ip at site ⊢
      cases site <;> decide) stableA ctl.stores,
    ⟨⟨post',post.back,sa.transfer csA ssA,cache.trans (cachesOf csA ssA),
      keep.trans ((Kept.raise a (sig j)).trans post.kept),post.debugctl.trans dz.debugctl,
      post.regs.trans zregs,post.flags.trans zflags,hf.trans stableA,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,carry⟩
  · exact (congrArg (·.RIP) svc.cpu).trans
      (out.1.trans (congrArg (fun p : Addr => p + 2) zpc))
  · exact (congrArg (·.DS) eqc).trans (by cases gs <;> exact dz.ds)
  · exact (congrArg (·.ES) eqc).trans (by cases gs <;> exact dz.es)
  · refine (congrArg (·.FS) svc.cpu).trans (out.2.2.2.2.2.2.1.trans ?_)
    cases gs <;> first | exact dz.fs | exact congrArg (fun s => withBase s v) dz.fs | simp [dz.fs]
  · refine (congrArg (·.GS) svc.cpu).trans (out.2.2.2.2.2.2.2.trans ?_)
    cases gs <;> first | exact dz.gs | exact congrArg (fun s => withBase s v) dz.gs | simp [dz.gs]
  · exact segT.transfer (congrArg (·.DS) eqc) (congrArg (·.ES) eqc) (congrArg (·.FS) eqc)
      (congrArg (·.GS) eqc)
  · exact (ordT.afterBase gs v).transfer (congrArg (·.DS) eqc) (congrArg (·.ES) eqc)
      (congrArg (·.FS) eqc) (congrArg (·.GS) eqc)

  · have pm := Schedule.trap_pauses_mxcsr path
    have rm := raise_mxcsr a (sig j)
    refine (congrArg (·.MXCSR) svc.cpu).trans ?_
    cases gs <;> exact rm.trans pm

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
