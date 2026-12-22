import Kernel.Proofs.UserFaultLeafRichReturn
import Kernel.Proofs.UserFaultLeafReturnGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {T U : Check}

theorem TickFacts.weaken (f : TickFacts w e sig b T) (imp : ∀ {k a c o}, U k a c o → T k a c o) :
    TickFacts w e sig b U where
  check hw edge step := f.check hw edge (imp step)
  guard hb edge step := f.guard hb edge (imp step)
  rx step := f.rx (imp step)
  rows hw step := f.rows hw (imp step)
  accounts hw step := f.accounts hw (imp step)
  roles step := f.roles (imp step)

end Kernel.Proofs.Direct.RunGuardCold

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (CanResume FastResult ExitRecord procWord Reloaded)
open Kernel.Proofs.Direct.SysTransition.FromTrap (SysretTick sysretUser)
open Kernel.Proofs.Direct.UserRun (UserMemory)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {l j : Nat}
  {b f a c : PlatformState} {v : Fin 16} {fs ret : Addr} {o : StepObs}

def SavedReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (v : Fin 16)
    (fw : Addr) : Check := fun j a c o =>
  RunGuardCold.FaultReturnTick w e sig j a c o ∨
    (SysretTick w e sig v fw j a c o ∧ RunGuardCold.FaultInstallEffect e sig j a c o)

theorem SavedReturn.phys {fw : Addr} (h : SavedReturn w e sig v fw j a c o) :
    SavedPhys w e sig v fw j a c o :=
  Or.imp (fun r => r.1) id h

theorem FaultLoaded.reloadReturn (h : FaultLoaded w e v fs b f)
    (hret : ret = 0x20749b ∨ ret = 0x2071d0)
    (word : memLoad f.cpu.external 0x123ff48 64 = ret)
    (mode : memLoad f.cpu.external (modeAddr v) 32 = 0) (ok : CanResume v f.cpu.external) :
    Registry.PC.ReturnJournal.Cert 152 (view f) (Reloaded v ret (view f)) := by
  rcases hret with rfl | rfl
  · exact Registry.PC.ReturnJournal.Checked.SlotModel.SysTransition.FaultSelection.reload
      (h.selection word mode) ok
  · exact Registry.PC.ReturnJournal.Checked.SlotModel.SysTransition.FastSelection.reload
      (h.fastSelection word mode) ok

theorem FaultLoaded.savedNullReturn (h : FaultLoaded w e v fs b f) (he : EnvValid c6iMetalLayout e)
    (hret : ret = 0x20749b ∨ ret = 0x2071d0)
    (word : memLoad f.cpu.external 0x123ff48 64 = ret)
    (mode : memLoad f.cpu.external (modeAddr v) 32 = 0) (ok : CanResume v f.cpu.external)
    (mem : UserMemory f.cpu.external) (mx : FxState.ValidMXCSR f.cpu.MXCSR)
    (prior : UserRun.Prior sig l f) (gdt : WordAt f.cpu.external 0x1200018 0x00cf13000000ffff)
    {old : X86.Helpers.Segment} (null : f.cpu.SS = nullDataSegment old) :
    Resume.PlanCost e sig (SavedReturn w e sig v (procWord v f.cpu.external 19)) 153 l f
      (fun m g => FastResult w f v ret (view f) g ∧ UserRun.AtUser w sig m v g) := by
  have cert := RunGuardCold.ScanLog.otherSites (h.reloadReturn hret word mode ok)
  refine ((RunGuardCold.followReturnPhys (k := l) (sig := sig) he h.ctx.ready h.ctx.back
    h.ctx.segments cert (.refl _)).history.map
    (Q := SavedReturn w e sig v (procWord v f.cpu.external 19))
    fun _ _ _ _ _ hit => .inl hit).bind (m := 1) ?_
  rintro n a ⟨path,_,ready,back,_,keep,data,cache,mxa,y,post,my⟩
  have tables : Frame BootPT.area f.cpu.external a.cpu.external :=
    post.tables.trans (my.ordinary.mem.mono fun _ hp => Direct.Inputs.tables hp)
  have ctxA := h.ctx.transfer ready back keep data (cache.cs h.ctx.cs) (cache.stack h.ctx.ss)
    tables
  have q := path.map fun _ _ _ _ _ h => InstallTick.ofRich h.1.1
  have memA := InstallTick.memory q h.ctx.ready ready keep mem back
  have selA : Trap.Selected w e v a :=
    ⟨ready,ctxA.segments,ctxA.system,ctxA.image,keep.root.trans h.root,memA,ctxA.busOff⟩
  have nullA : a.cpu.SS = nullDataSegment old := cache.null old null
  have sctx := Direct.SysTransition.FromTrap.Context.ofRoles ctxA.cs nullA ready.core.stack
    ctxA.nonCode ctxA.flatStack ctxA.data
  have priorA : UserRun.Prior sig n a :=
    path.fold (UserRun.Prior sig) prior fun _ _ _ _ _ _ step => step.1.1.1.1.1.prior
  have mxA : FxState.ValidMXCSR a.cpu.MXCSR := by rw [mxa]; exact mx
  apply ((Direct.SysTransition.FromTrap.sysretUserPhys (sig := sig) (k := n) he selA sctx post.ready my.ordinary (data.ordinary h.ordinary)
    mxA priorA ((InstallTick.tablesSpan q).gdt gdt)).map
    (Q := SavedReturn w e sig v (procWord v f.cpu.external 19))
    fun _ _ _ _ _ s => .inr s).weaken
  rintro m g ⟨out,user⟩
  exact ⟨⟨data.trans out.data,a,y,post,my.ordinary,out⟩,user⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution Kernel.Spec.PageTable RunSecurity
open Schedule.UserReturn
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {i : Fin 16} {m : Ram} {x : View} {ip usp f : Addr}

def IretReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => IretTickStrong w e sig k a c o ∧ RunGuardCold.FaultInstallEffect e sig k a c o ∧
    (SlotModel.Trap.Interruption w e sig k a c o ∨
      ((∃ t, Kernel.Proofs.Direct.InterruptReplay.Uniform e (raiseSignal (sig k) a) t) ∧
        Frame (Resume.StableByte w) a.cpu.external c.cpu.external))

theorem IretReturn.phys {a c : PlatformState} {o : StepObs} (h : IretReturn w e sig k a c o) :
    IretPhys w e sig k a c o :=
  ⟨h.1,h.2.1,h.2.2.imp .inl fun u => u.1⟩

theorem IretReturn.stable {a c : PlatformState} {o : StepObs} (h : IretReturn w e sig k a c o) :
    Frame (Resume.StableByte w) a.cpu.external c.cpu.external :=
  h.2.2.elim (fun p => p.stable) fun u => u.2

theorem iretReturn (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (state : ExitState b)
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i) (sys : UserState.System b.cpu)
    (image : UserState.Image b.cpu.external) (mem : UserRun.UserMemory b.cpu.external)
    (dbg : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (data : UserAccess.OrdinaryData b.cpu) (mx : FxState.ValidMXCSR b.cpu.MXCSR)
    (gdt : WordAt b.cpu.external 0x1200018 0x00cf13000000ffff)
    (p : SlotModel.Schedule.Popped m x) (mt : Matches x (view b))
    (stack : UserStack x.ram ip usp (SysTransition.sanitize f)) (low : ip.toNat < 2^47) :
    Resume.PlanCost e sig (IretReturn w e sig) 1 k b
      (fun j c => Entered i x ip usp c ∧ DataExit b c ∧ UserRun.Ready i c ∧
        UserRun.Conditions w sig j c ∧ Frame (Resume.StableByte w) b.cpu.external c.cpu.external) := by
  have pc : b.cpu.RIP = 0x2071c6 := mt.pc.trans p.pc
  have no : Registry.PC.skip b := by
    unfold Registry.PC.skip
    rw [pc]
    decide
  refine SlotModel.Trap.afterPausesPhys (SlotModel.Trap.handler env) ready mem.trap
    state.segments (pc.symm ▸ encoded.1) no (by rw [pc]; decide)
    (fun _ _ _ _ _ pause ctl skip away => ⟨⟨⟨.inl (.inl pause),ctl,trap_checked (.inl pause),
      SlotModel.FaultDispatch.PrepCleanup.pauseKept pause,pause.beforeStore.skip.flag,skip⟩,
      pause.beforeStore,(show SlotModel.Trap.Checked w e sig _ _ _ _ from .inl pause).live.quiet.2.2,
      fun _ => RunIngress.PairedAll.trapExit (i := 0) (f := 0) (.inl (.inl pause))⟩,
      .pause ready.world pause away,.inl pause⟩) ?_
  intro j a _ path ha _ sa keep saved _ ma fr clear
  have memory := SlotModel.memoryStable ready.world mem fr ha.backed
  have off : a.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0 := by rw [saved.debugctl,dbg]
  have pt : Frame BootPT.area b.cpu.external a.cpu.external :=
    ma.ordinary.mem.mono fun _ hp => Direct.Inputs.tables hp
  have current := state.pauses sa saved path
  have site := AtIret.of_exit env ha current clear p (mt.trans ma.ordinary) stack low
  obtain ⟨c,o,edge,ctl,user,out,log,carry⟩ := handoff_exit env ha current
    clear (keep.root.trans root) (sys.transfer keep.regs) (ha.image image pt)
    memory off p (mt.trans ma.ordinary) stack low
  have desc : Frame Descriptors.Area b.cpu.external a.cpu.external :=
    fr.mono fun _ hp => (Registry.slot_fixed ready.world (.inl (.inr hp))).1
  have after := out.before saved desc (Schedule.trap_pauses_mxcsr path)
  have apc : a.cpu.RIP = 0x2071c6 := ma.ordinary.pc.trans pc
  have aSkip : Registry.PC.skip a := by
    unfold Registry.PC.skip
    rw [apc]
    decide
  have kept : Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external :=
    ctl.frame.mono fun _ hp => (Direct.Inputs.stable ready.world (Registry.PC.Journal.kept_input hp)).2
  have flag : ∀ u v, (MacLog.flagAddr u,v) ∉ storesAt e (raiseSignal (sig j) a) := by
    intro u v hit
    rw [ctl.stores] at hit
    cases hit
  obtain ⟨before,quiet⟩ := NicAdmin.Mac.control ctl log
  exact ⟨c,o,edge,⟨⟨⟨.inr ⟨ctl,log,user.source.slot.user.cpl⟩,
      ⟨fun _ => apc.symm ▸ encoded.1,ha.masked⟩,control_uniform ctl site.uniform,kept,flag,aSkip⟩,
      before,quiet,fun _ => RunIngress.PairedAll.any
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,_,_,site⟩))))))⟩,
      .clean ha clear (by rw [apc]; decide) (ctl.frame.mono fun _ hp => hp.2) ctl.stores,
      .inr ⟨⟨_,site.uniform⟩,ctl.frame.mono fun _ hp => hp.2⟩⟩,
    ⟨user,after,user.ready after state.data data,
      user.conditions after ctl.support (fun pending => clear (carry pending)) mx gdt,
      fr.trans (ctl.frame.mono fun _ hp => hp.2)⟩,carry⟩

end Kernel.Proofs.Direct.KeyHandoff

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.FaultDispatch.PrepCleanup (RichStep followRichMx)
open SlotModel.Schedule (Restored Popped flagsRam TrapFrame)
open KeyHandoff (IretTick IretTickStrong iretStrongPlan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {b0 f : PlatformState} {l : Nat} {v : Fin 16} {fs ret entry sp : Addr}

def FreshReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => FaultReturnTick w e sig k a c o ∨ KeyHandoff.IretReturn w e sig k a c o

theorem FreshReturn.phys {k : Nat} {a c : PlatformState} {o : StepObs}
    (h : FreshReturn w e sig k a c o) : FreshPhys w e sig k a c o :=
  Or.imp (fun r => r.1) KeyHandoff.IretReturn.phys h

theorem freshTrapReturnReturn (he : EnvValid c6iMetalLayout e)
    (loaded : SlotModel.FaultDispatch.FaultLoaded w e v fs b0 f)
    (mem : UserRun.UserMemory f.cpu.external) (mx : FxState.ValidMXCSR f.cpu.MXCSR)
    (gdt : WordAt f.cpu.external 0x1200018 0x00cf13000000ffff)
    (word : memLoad f.cpu.external 0x123ff48 64 = ret) (ok : ret = 0x20749b ∨ ret = 0x2071d0)
    (ctx : RoleLoader.Context f.cpu.external v entry sp)
    (lo : entry.toNat < 2^47) (hi : sp.toNat < 2^47) :
    Resume.PlanCost e sig (FreshReturn w e sig) 157 l f
      (FreshTrapVisit w e sig v ret entry sp l f) := by
  have r := loaded.atRestore
  have c := loaded.ctx
  have cert : Registry.PC.ReturnJournal.Cert 156 (view f) (TrapFrame v ret entry sp (view f)) := by
    rcases ok with rfl | rfl
    · exact Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.fault_fresh_return r.pc r.saved.off
        r.saved.tf r.sp word ctx lo hi
    · exact Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.restart_return r.pc r.saved.off
        r.saved.tf r.sp word ctx lo hi
  have sel : SlotModel.Trap.Selected w e v f :=
    ⟨c.ready,c.segments,c.system,c.image,loaded.root,mem,c.busOff⟩
  have plan := followReturnPhys (k := l) (sig := sig) he c.ready mem.trap c.segments
    (ScanLog.otherSites cert)
    (SlotModel.FaultDispatch.trapMatchesSelf (view f))
  refine (plan.history.map (Q := FreshReturn w e sig) fun _ _ _ _ _ s => Or.inl s).bind
    (m := 1) ?_
  rintro m a ⟨path,len,ra,ba,sa,keep,data,cache,mxEq,z,frame,mz⟩
  have tablesQ : Frame BootPT.area (view f).ram z.ram := frame.tables
  obtain ⟨y,rest,pop,stack,zero⟩ := frame
  have frames : Frame BootPT.area f.cpu.external a.cpu.external := fun p hp =>
    (mz.ordinary.mem p (Direct.Inputs.tables hp)).trans (tablesQ p hp)
  have steps := path.map (Q := SlotModel.Trap.Checked w e sig) fun _ _ _ _ _ hit => hit.1.1.1.1.1
  have selA : SlotModel.Trap.Selected w e v a :=
    ⟨ra,sa,sel.system.transfer keep.regs,ra.image sel.image frames,keep.root.trans sel.root,
      SlotModel.Trap.Checked.memory steps sel.ready ra keep sel.memory ba,
      by rw [data.debugctl]; exact sel.off⟩
  have ctxA := c.transfer ra ba keep data (cache.cs c.cs) (cache.stack c.ss) frames
  have state : Schedule.UserReturn.ExitState a :=
    ⟨ctxA.segments,ctxA.data,ctxA.nonCode,ctxA.flatStack⟩
  have gdtA := (SlotModel.Trap.Checked.tables steps).gdt gdt
  have mxA : FxState.ValidMXCSR a.cpu.MXCSR := by rw [mxEq]; exact mx
  have ordA : UserAccess.OrdinaryData a.cpu := data.ordinary loaded.ordinary
  have iret := KeyHandoff.iretReturn (sig := sig) (k := m) he ra state selA.root selA.system selA.image
    selA.memory selA.off ordA mxA gdtA pop mz.ordinary stack lo
  apply (iret.history.map (Q := FreshReturn w e sig) fun _ _ _ _ _ s => Or.inr s).weaken
  rintro t q ⟨tail,len2,entered,dx,ready,cond,stable⟩
  exact ⟨m,a,y,z,path.map fun _ _ _ _ _ s => s.1.1,len,selA,keep,data,rest,pop,mz,
    tail.map fun _ _ _ _ _ s => s.1.tick,len2,
    entered,dx,ready,cond,stable,entered.rax.trans zero⟩

theorem savedReturnFacts {fw : Addr} : TickFacts w e sig b (SlotModel.FaultDispatch.SavedReturn w e sig v fw) :=
  savedFacts.weaken SlotModel.FaultDispatch.SavedReturn.phys

theorem freshReturnFacts : TickFacts w e sig b (FreshReturn w e sig) :=
  freshFacts.weaken FreshReturn.phys

end Kernel.Proofs.Direct.RunGuardCold
