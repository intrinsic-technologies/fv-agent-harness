import Kernel.Proofs.RoleLoaderFaultFresh
import Kernel.Proofs.UserFaultSurvivorStrong
import Kernel.Proofs.NicAdminMacKernel

variable [Kernel.Proofs.NetworkConfig]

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

structure IretTickStrong (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  tick : IretTick w e sig k a c o
  before : RunMac.BeforeStore e (raiseSignal (sig k) a)
  quiet : o.mmioWrites = []
  paired : ∀ base, RunIngress.PairedAll w e sig base k a c o

theorem IretTickStrong.strong {a c : PlatformState} {o : StepObs}
    (s : IretTickStrong w e sig k a c o) (base : PlatformState) :
    Assembly.Slice.StrongTick w e sig base k a c o :=
  SlotModel.FaultDispatch.strongOf (s.tick.checked base) s.before s.quiet (s.paired base)

theorem iretStrongPlan (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (state : ExitState b)
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i) (sys : UserState.System b.cpu)
    (image : UserState.Image b.cpu.external) (mem : UserRun.UserMemory b.cpu.external)
    (dbg : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (data : UserAccess.OrdinaryData b.cpu) (mx : FxState.ValidMXCSR b.cpu.MXCSR)
    (gdt : WordAt b.cpu.external 0x1200018 0x00cf13000000ffff)
    (p : SlotModel.Schedule.Popped m x) (mt : Matches x (view b))
    (stack : UserStack x.ram ip usp (SysTransition.sanitize f)) (low : ip.toNat < 2^47) :
    Resume.PlanCost e sig (IretTickStrong w e sig) 1 k b
      (fun j c => Entered i x ip usp c ∧ DataExit b c ∧ UserRun.Ready i c ∧
        UserRun.Conditions w sig j c ∧ Frame (Resume.StableByte w) b.cpu.external c.cpu.external) := by
  have pc : b.cpu.RIP = 0x2071c6 := mt.pc.trans p.pc
  have no : Registry.PC.skip b := by
    unfold Registry.PC.skip
    rw [pc]
    decide
  refine SlotModel.Trap.afterPausesControl (SlotModel.Trap.handler env) ready mem.trap
    state.segments (pc.symm ▸ encoded.1) no
    (fun _ _ _ _ _ pause ctl skip => ⟨⟨.inl (.inl pause),ctl,trap_checked (.inl pause),
      SlotModel.FaultDispatch.PrepCleanup.pauseKept pause,pause.beforeStore.skip.flag,skip⟩,
      pause.beforeStore,(show SlotModel.Trap.Checked w e sig _ _ _ _ from .inl pause).live.quiet.2.2,
      fun _ => RunIngress.PairedAll.trapExit (i := 0) (f := 0) (.inl (.inl pause))⟩) ?_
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
  exact ⟨c,o,edge,⟨⟨.inr ⟨ctl,log,user.source.slot.user.cpl⟩,
      ⟨fun _ => apc.symm ▸ encoded.1,ha.masked⟩,control_uniform ctl site.uniform,kept,flag,aSkip⟩,
      before,quiet,fun _ => RunIngress.PairedAll.any
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,_,_,site⟩))))))⟩,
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

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b0 f : PlatformState} {l : Nat} {v : Fin 16} {fs ret entry sp : Addr}

def FreshTrapStrongStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => RichStep w e sig k a c o ∨ IretTickStrong w e sig k a c o

theorem FreshTrapStrongStep.strong {k : Nat} {a c : PlatformState} {o : StepObs}
    (s : FreshTrapStrongStep w e sig k a c o) (base : PlatformState) :
    Assembly.Slice.StrongTick w e sig base k a c o :=
  s.elim (fun r => SlotModel.FaultDispatch.PrepCleanup.RichStep.strong r base)
    fun t => t.strong base

end Kernel.Proofs.Direct.RunGuardCold
