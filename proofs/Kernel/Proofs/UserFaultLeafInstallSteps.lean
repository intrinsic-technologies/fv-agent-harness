import Kernel.Proofs.UserFaultLeafInstallTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (StartDetail StartCheck)
open Kernel.Proofs.Direct.SlotModel.Schedule (LoadSite)
open Registry.PC.Journal (kept kept_input)
open Kernel.Proofs.Direct.UserRun (TableFrame UserMemory)
open NetRun.DenialVisit (PassiveBytes)
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {b c x : PlatformState} {v : Fin 16}

abbrev InstallInner (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => ((StartDetail w e sig k a c o ∧ ¬ Resume.Pending (raiseSignal (sig k) a)) ∨
      (Trap.Checked w e sig k a c o ∧ RunControl a)) ∧
    Frame kept a.cpu.external c.cpu.external ∧ RunMac.BeforeStore e (raiseSignal (sig k) a)

theorem installPausesAt {R : Resume.Post} {n : Nat} (handler : Trap.Handler w e sig)
    (h : Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (text : inText b.cpu.RIP) (no : Registry.PC.skip b)
    (away : b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (step : ∀ {k a}, n ≤ k → Span e sig (Trap.Interruption w e sig) n b k a →
      Ready w e a → UserRun.TrapBacked a.cpu.external → Trap.Segments a → SlotModel.Kept b a →
      DataKept b a → Trap.Caches b a → Trap.Matches (view b) (view a) →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig k) a) →
      ∃ c o, Edge e sig k a c o ∧ InstallInner w e sig k a c o ∧
        RunGuardCold.FaultInstallEffect e sig k a c o ∧ R (k+1) c ∧ Resume.Carries sig k a c) :
    Resume.PlanCost e sig (RunGuardCold.FaultInstallTick w e sig) 1 n b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Span e sig (Trap.Interruption w e sig) n b k a ∧ Ready w e a ∧
        UserRun.TrapBacked a.cpu.external ∧ Trap.Segments a ∧ SlotModel.Kept b a ∧ DataKept b a ∧
        Trap.Caches b a ∧ Trap.Matches (view b) (view a) ∧
        Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨.zero _ _,h,back,seg,.refl _,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a le _ ⟨path,ha,ba,sa,kept,data,cache,mt,hf⟩ blocked
    have raised := ha.raise (sig k)
    obtain ⟨c,o,edge,hp,eff,post,carry⟩ := step le path ha ba sa kept data cache mt hf
      (fun p => blocked ⟨p,raised.free,raised.run.movss⟩)
    exact ⟨c,o,edge,⟨⟨hp,fun eq => no (mt.pc.symm.trans eq)⟩,eff⟩,post,carry⟩
  · rintro k a _ _ ⟨path,ha,ba,sa,kept,data,cache,mt,hf⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨_,d,c,o,r,p⟩ := handler ha sa (ip.symm ▸ text) go
    have ctrl : RunControl a := ⟨fun _ => ip.symm ▸ text,ha.masked⟩
    have noD : Registry.PC.skip d := by
      unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    have awayD : d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
      rw [p.trip.delivery.rip]
      decide
    exact ⟨_,c,p.trip.detour
      ⟨⟨⟨.inr ⟨.inl (.enter p),ctrl⟩,PrepCleanup.pauseKept (.enter p),
          (Trap.Interruption.enter p).beforeStore⟩,fun eq => no (ip.symm.trans eq)⟩,
        .pause ha.world (.enter p) (ip.symm ▸ away)⟩
      ⟨⟨⟨.inr ⟨.inl (.leave p),FaultDispatch.Journal.mid p⟩,PrepCleanup.pauseKept (.leave p),
          (Trap.Interruption.leave p).beforeStore⟩,noD⟩,
        .pause ha.world (.leave p) awayD⟩,
      ⟨path.trans p.detour.span,p.ready,p.backing ba,p.segments,
      kept.trans p.kept,data.trans p.data,cache.trans p.caches,mt.trans p.matchesView,
      hf.trans p.trip.restore.frame⟩,p.consumes⟩

theorem fxRestorePhys (he : EnvValid c6iMetalLayout e) (hw : valid w) (ctx : Context w e b)
    (site : LoadSite v b) (image : FxState.ValidSlot b.cpu.external v) :
    Resume.PlanCost e sig (RunGuardCold.FaultInstallTick w e sig) 1 k b (fun _ c =>
      Context w e c ∧ Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
      Frame Inputs b.cpu.external c.cpu.external ∧ c.cpu.RIP = 0x2074c4 ∧
      c.cpu.GPR = b.cpu.GPR ∧ FxState.ValidMXCSR c.cpu.MXCSR) := by
  have text : inText b.cpu.RIP := site.pc.symm ▸ FxState.restore_code.1
  refine installPausesAt (Trap.handler he) ctx.ready ctx.back ctx.segments text
    (fun eq => absurd (site.pc.symm.trans eq) (by decide))
    (by rw [site.pc]; decide) ?_
  intro j a _ path ha ba _ keep data caches ma hf clear
  have loc : a.cpu.RIP = 0x2074c0 := ma.pc.trans site.pc
  have regs : a.cpu.GPR = b.cpu.GPR := ma.regs
  have src : a.cpu.GPR[7] = FxState.slot v := by rw [regs]; exact site.src
  have same : Frame (FxState.Save.region v) b.cpu.external a.cpu.external :=
    ma.ordinary.mem.mono fun _ hp => .inl (FxState.Save.region_workspace v hp)
  have valid := image.frame same
  obtain ⟨c,o,r⟩ := FxState.restore_live ha clear loc v src valid
  obtain ⟨start,eq,stable⟩ := Schedule.start_restore_action ha clear loc src valid r
  have back : UserRun.TrapBacked c.cpu.external := by
    apply Trap.Present.trap
    intro addr hp
    rw [stable addr (Trap.Inputs.stable ha.world hp)]
    exact Trap.Present.ofTrap ha.present ba addr hp
  have cs : c.cpu.CS = a.cpu.CS := (congrArg (·.CS) eq).trans (raised_segments (sig j) a).1
  have ss : c.cpu.SS = a.cpu.SS := (congrArg (·.SS) eq).trans (raised_segments (sig j) a).2
  have cache : Trap.Caches b c := caches.trans (cachesOf cs ss)
  have fr : Frame Inputs b.cpu.external c.cpu.external :=
    ma.ordinary.mem.trans (stable.mono fun _ hp => Inputs.stable hw hp)
  have dk : DataKept b c := data.trans ((DataKept.raise a (sig j)).trans (.fixed eq))
  have kc : Kept b c := keep.trans r.kept
  have tables : Frame BootPT.area b.cpu.external c.cpu.external :=
    fr.mono fun _ hp => Direct.Inputs.tables hp
  refine ⟨c,o,r.edge,⟨.inl ⟨⟨start,.restore ha clear loc src valid⟩,clear⟩,
      stable.mono fun _ hp => Inputs.stable ha.world (kept_input hp),
      RunMac.BeforeStore.high start.log fun p v mem => by rw [r.stores] at mem; cases mem⟩,
    .clean ha clear (by rw [loc]; decide) stable r.stores,
    ⟨ctx.transfer r.ready back kc dk (cache.cs ctx.cs) (cache.stack ctx.ss) tables,kc,dk,cache,fr,
      r.pc,r.regs.trans regs,r.valid⟩,r.carry⟩

theorem fxRetPhys (he : EnvValid c6iMetalLayout e) (hw : valid w) (ctx : Context w e b)
    (pc : b.cpu.RIP = 0x2074c4) (sp : b.cpu.GPR[4] = 0x123ff18)
    (word : memLoad b.cpu.external 0x123ff18 64 = 0x201f90) :
    Resume.PlanCost e sig (RunGuardCold.FaultInstallTick w e sig) 1 k b (fun _ c =>
      Context w e c ∧ Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
      Frame Inputs b.cpu.external c.cpu.external ∧ c.cpu.RIP = 0x201f90 ∧
      c.cpu.GPR[4] = 0x123ff20 ∧ KeepsRegs [4] b.cpu.GPR c.cpu.GPR ∧ c.cpu.MXCSR = b.cpu.MXCSR) := by
  have text : inText b.cpu.RIP := by rw [pc]; exact FxState.restore_ret.1
  have safe : Inside Inputs 0x123ff18 8 := by direct_bounds
  have top : memLoad b.cpu.external b.cpu.GPR[4] 64 = 0x201f90 := by rw [sp]; exact word
  refine installPausesAt (Trap.handler he) ctx.ready ctx.back ctx.segments text
    (fun eq => absurd (pc.symm.trans eq) (by decide))
    (by rw [pc]; decide) ?_
  intro j a _ path ha ba _ keep data caches ma hf clear
  have loc : a.cpu.RIP = 0x2074c4 := ma.pc.trans pc
  have site : Trap.Site a.cpu.RIP Form.ret := loc.symm ▸ Trap.Site.ofSlot Schedule.ip2074c4
  have stack : Inside Inputs b.cpu.GPR[4] 8 := by rw [sp]; exact safe
  have low : (memLoad b.cpu.external b.cpu.GPR[4] 64).toNat < 2^30 := by rw [top]; decide
  have guard : Form.ret.guard (view b) := ⟨stack,low⟩
  obtain ⟨g,eq⟩ := site.stable ma guard
  obtain ⟨c,o,edge,r,post,bc,res,carry⟩ := Trap.ordinary ha ba clear site g
  rw [eq] at res
  have out := (ma.apply _).trans res
  have regs : c.cpu.GPR = (view b).put 4 ((view b).sp + 8) := out.regs
  have ctrl : RunControl a := ⟨fun _ => by rw [loc]; exact FxState.restore_ret.1,ha.masked⟩
  have cache : Trap.Caches b c := caches.trans r.caches
  have kc : Kept b c := keep.trans r.kept
  have dk : DataKept b c := data.trans r.data
  have fr : Frame Inputs b.cpu.external c.cpu.external :=
    ma.ordinary.mem.trans ((Schedule.trap_ret_stable r).mono fun _ hp => Inputs.stable hw hp)
  have tables : Frame BootPT.area b.cpu.external c.cpu.external :=
    fr.mono fun _ hp => Direct.Inputs.tables hp
  obtain ⟨t,issue,svc⟩ := r.bus
  have files : Frame kept a.cpu.external c.cpu.external :=
    PrepCleanup.trapIssueFrame (P := kept) issue r.before.world svc (fun _ hp => kept_input hp)
      fun q v hit hp => (PrepCleanup.retSafe _ _).2 q v hit hp
  have before : RunMac.BeforeStore e (raiseSignal (sig j) a) :=
    issue.beforeStore (PrepCleanup.retSafe _ _).1
  have passive : Frame PassiveBytes a.cpu.external c.cpu.external :=
    PrepCleanup.trapIssueFrame (P := PassiveBytes) issue r.before.world svc
      (fun _ hp => PassiveBytes.input hp) fun q v hit _ => by
        cases hit
  have log : Avoids PassiveBytes (storesAt e (raiseSignal (sig j) a)) := by
    rw [issue.log]
    exact ⟨(PrepCleanup.retSafe _ _).1,fun q v hit => by cases hit⟩
  refine ⟨c,o,edge,⟨.inr ⟨.inr ⟨_,r⟩,ctrl⟩,files,before⟩,
    .normal ⟨files.mono (fun _ hp => .inr (NetRun.DenialVisit.rowFileBytes hp)),
      fun _ pc _ _ => by rw [loc] at pc; exact absurd pc (by decide)⟩
      (by rw [loc]; decide) passive (.inr log),
    ⟨ctx.transfer post bc kc dk (cache.cs ctx.cs) (cache.stack ctx.ss) tables,kc,dk,cache,fr,
      out.pc.trans top,?_,?_,(Schedule.trap_ret_mxcsr edge r).trans (Schedule.trap_pauses_mxcsr path)⟩,
    carry⟩
  · rw [regs]
    simp [View.put,View.sp,View.reg,view,sp] <;> decide
  · intro q hq away
    simp at away
    rw [regs]
    simp [View.put,Ne.symm away,view]

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
