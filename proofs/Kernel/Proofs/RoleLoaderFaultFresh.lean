import Kernel.Proofs.RunGuardAnswerFreshRoute
import Kernel.Proofs.SysTransitionFaultJump
import Kernel.Proofs.PrepCleanupFollowRichMx
import Kernel.Proofs.KeyAfterTrap
import Kernel.Proofs.UserFaultSurvivorSegs
import Kernel.Proofs.UserFaultCheckedResume
import Kernel.Proofs.UserFaultCheckedSwitchRich
import Kernel.Proofs.UserFaultGuardControl

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule (stackTF)
open Kernel.Proofs.Direct.Schedule.UserReturn (UserStack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x : View} {i : Fin 16} {ip sp ret : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem fault_iret (pc : x.pc = 0x20749b) (mode : x.regs[0] ≠ 0) :
    Cert 4 x (Direct.Schedule.Routed x 0x20715c) := by
  refine (TrapLanding.to_exit pc).bind (m := 3) ?_
  rintro a rfl
  have jump := trap_exit (x := {x with pc := 0x2070b7}) rfl
  rw [ite_eq_right mode] at jump
  exact jump.weaken fun _ h => ⟨h.pc,h.regs,h.ram⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Restored.fault_role {y : View} (r : Restored i 0x20749b x y) (mode : y.regs[0] ≠ 0)
    (ok : ValidFrame y.ram) : Cert 35 y (Popped (flagsRam y.ram)) := by
  refine (fault_iret r.pc mode).bind (m := 31) fun a h => ?_
  have tf : a.regs[7] = 0x123ff50 := by rw [h.regs]; simp [View.put,r.sp,stackTF]
  have back := prepare_iret h.pc tf (by rw [h.ram]; exact ok)
  rw [h.ram] at back
  exact back

def TrapFrame (i : Fin 16) (ret ip sp : Addr) (x z : View) : Prop :=
  ∃ y, Restored i ret x y ∧ Popped (flagsRam y.ram) z ∧
    UserStack z.ram ip sp (Direct.SysTransition.sanitize 2) ∧ z.regs[0] = 0

omit [Kernel.Proofs.NetworkConfig] in
theorem fault_fresh_return (pc : x.pc = 0x201fc1) (r12 : x.regs[12] = stride i)
    (tf : x.regs[3] = stackTF) (rsp : x.regs[4] = 0x123ff20)
    (rd : memLoad x.ram 0x123ff48 64 = 0x20749b) (ctx : RoleLoader.Context x.ram i ip sp)
    (ipLow : ip.toNat < 2^47) (spLow : sp.toNat < 2^47) :
    Cert 156 x (TrapFrame i 0x20749b ip sp x) := by
  refine (schedule_return pc r12 tf rsp rd (by decide)).bind (m := 35) fun y r => ?_
  obtain ⟨ok,entry,rsp',fl⟩ := r.initial ctx ipLow spLow
  refine (r.fault_role (by rw [(r.loaded ctx).1]; decide) ok).weaken fun z p => ?_
  refine ⟨y,r,p,?_,?_⟩
  · have stack := r.stack ok
    rw [entry,rsp',fl,← p.ram] at stack
    exact stack
  · rw [r.pop_rax p]
    exact ctx.words 14 (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem TrapFrame.tables {z : View} (h : TrapFrame i ret ip sp x z) :
    Frame BootPT.area x.ram z.ram := by
  obtain ⟨_,r,p,_⟩ := h
  exact (Registry.scheduler_return r p).mono fun _ hp => .inl hp

end Kernel.Proofs.Direct.SlotModel.Schedule

namespace Kernel.Proofs.Registry.PC.Journal
open Direct
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
registry_journal SlotModel.Schedule.fault_fresh_return
end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.Trap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b : PlatformState}

theorem afterPausesControl {P : Check} {R : Resume.Post} (handler : Handler w e sig)
    (h : Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Segments b)
    (text : inText b.cpu.RIP) (no : Registry.PC.skip b)
    (check : ∀ k a c o, Edge e sig k a c o → Interruption w e sig k a c o → RunControl a →
      Registry.PC.skip a → P k a c o)
    (step : ∀ {k a}, i ≤ k → Span e sig (Interruption w e sig) i b k a →
      Ready w e a → UserRun.TrapBacked a.cpu.external → Segments a → Kept b a → DataKept b a →
      Caches b a → Matches (view b) (view a) →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig k) a) →
      ∃ c o, Edge e sig k a c o ∧ P k a c o ∧ R (k+1) c ∧ Resume.Carries sig k a c) :
    Resume.PlanCost e sig P 1 i b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Span e sig (Interruption w e sig) i b k a ∧ Ready w e a ∧
        UserRun.TrapBacked a.cpu.external ∧ Segments a ∧ Kept b a ∧ DataKept b a ∧ Caches b a ∧
        Matches (view b) (view a) ∧ Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨.zero _ _,h,back,seg,.refl _,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a le _ ⟨path,ha,ba,sa,kept,data,cache,mt,hf⟩ blocked
    have raised := ha.raise (sig k)
    exact step le path ha ba sa kept data cache mt hf (fun p => blocked ⟨p,raised.free,raised.run.movss⟩)
  · rintro k a _ _ ⟨path,ha,ba,sa,kept,data,cache,mt,hf⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨_,d,c,o,r,p⟩ := handler ha sa (ip.symm ▸ text) go
    have noA : Registry.PC.skip a := by
      unfold Registry.PC.skip at no ⊢
      rw [ip]
      exact no
    have noD : Registry.PC.skip d := by
      unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    have det : Resume.Detour e sig P k a (k+2) c :=
      p.trip.detour (check _ _ _ _ p.trip.enter (.enter p) ⟨fun _ => ip.symm ▸ text,ha.masked⟩ noA)
        (check _ _ _ _ p.trip.leave (.leave p) (FaultDispatch.Journal.mid p) noD)
    exact ⟨_,c,det,⟨path.trans p.detour.span,p.ready,p.backing ba,p.segments,
      kept.trans p.kept,data.trans p.data,cache.trans p.caches,mt.trans p.matchesView,
      hf.trans p.trip.restore.frame⟩,p.consumes⟩

end Kernel.Proofs.Direct.SlotModel.Trap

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

structure IretTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  step : TrapReturn w e sig k a c o
  control : RunControl a
  guard : GuardCheck e sig k a c o
  kept : Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external
  flag : ∀ u v, (MacLog.flagAddr u,v) ∉ storesAt e (raiseSignal (sig k) a)
  skip : Registry.PC.skip a

theorem iretTickPlan (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (state : ExitState b)
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i) (sys : UserState.System b.cpu)
    (image : UserState.Image b.cpu.external) (mem : UserRun.UserMemory b.cpu.external)
    (dbg : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (data : UserAccess.OrdinaryData b.cpu) (mx : FxState.ValidMXCSR b.cpu.MXCSR)
    (gdt : WordAt b.cpu.external 0x1200018 0x00cf13000000ffff)
    (p : SlotModel.Schedule.Popped m x) (mt : Matches x (view b))
    (stack : UserStack x.ram ip usp (SysTransition.sanitize f)) (low : ip.toNat < 2^47) :
    Resume.PlanCost e sig (IretTick w e sig) 1 k b
      (fun j c => Entered i x ip usp c ∧ DataExit b c ∧ UserRun.Ready i c ∧
        UserRun.Conditions w sig j c ∧ Frame (Resume.StableByte w) b.cpu.external c.cpu.external) := by
  have pc : b.cpu.RIP = 0x2071c6 := mt.pc.trans p.pc
  have no : Registry.PC.skip b := by
    unfold Registry.PC.skip
    rw [pc]
    decide
  refine SlotModel.Trap.afterPausesControl (SlotModel.Trap.handler env) ready mem.trap
    state.segments (pc.symm ▸ encoded.1) no
    (fun _ _ _ _ _ pause ctl skip => ⟨.inl (.inl pause),ctl,trap_checked (.inl pause),
      SlotModel.FaultDispatch.PrepCleanup.pauseKept pause,pause.beforeStore.skip.flag,skip⟩) ?_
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
  exact ⟨c,o,edge,⟨.inr ⟨ctl,log,user.source.slot.user.cpl⟩,
      ⟨fun _ => apc.symm ▸ encoded.1,ha.masked⟩,control_uniform ctl site.uniform,kept,flag,aSkip⟩,
    ⟨user,after,user.ready after state.data data,
      user.conditions after ctl.support (fun pending => clear (carry pending)) mx gdt,
      fr.trans (ctl.frame.mono fun _ hp => hp.2)⟩,carry⟩

namespace IretTick
variable {a c : PlatformState} {o : StepObs} (s : IretTick w e sig k a c o)
include s

theorem checked (base : PlatformState) : Assembly.Slice.CheckedTick w e sig base k a c o := by
  refine ⟨⟨s.step.priv,s.control,s.step.run,s.step.modelReplay,.inl ?_⟩,s.guard⟩
  rcases s.step with step | act
  · exact step.live.uart
  · exact act.1.live.uart

theorem tables : UserRun.TableFrame a c := by
  rcases s.step with step | act
  · exact step.descriptors
  · exact UserRun.TableFrame.stable act.1.ready.world (act.1.frame.mono fun _ hp => hp.2)

theorem guarded (hw : valid w) : RunService.GuardedCpu w e sig k a c o := by
  rcases s.step with step | ⟨ctl,log,_⟩
  · exact ⟨RunService.QuietCpu.trap step,EgressRun.NicFrame.trap hw step,step.replays,s.flag⟩
  · exact ⟨RunService.QuietCpu.control ctl log,EgressRun.NicFrame.empty log ctl.stores,log,s.flag⟩

end IretTick

end Kernel.Proofs.Direct.KeyHandoff

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.FaultDispatch.PrepCleanup (RichStep followRichMx)
open SlotModel.Schedule (Restored Popped flagsRam TrapFrame)
open KeyHandoff (IretTick iretTickPlan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b0 f : PlatformState} {l : Nat} {v : Fin 16} {fs ret entry sp : Addr}

def FreshTrapStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => RichStep w e sig k a c o ∨ IretTick w e sig k a c o

def FreshTrapVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (v : Fin 16)
    (ret entry sp : Addr) (l : Nat) (f : PlatformState) (t : Nat) (z : PlatformState) : Prop :=
  ∃ m a y u, Span e sig (RichStep w e sig) l f m a ∧ l + 156 ≤ m ∧
    SlotModel.Trap.Selected w e v a ∧ SlotModel.Kept f a ∧ SlotModel.DataKept f a ∧
    Restored v ret (view f) y ∧ Popped (flagsRam y.ram) u ∧ SlotModel.Trap.Matches u (view a) ∧
    Span e sig (IretTick w e sig) m a t z ∧ m + 1 ≤ t ∧
    Schedule.UserReturn.Entered v u entry sp z ∧ Schedule.UserReturn.DataExit a z ∧
    UserRun.Ready v z ∧ UserRun.Conditions w sig t z ∧
    Frame (Resume.StableByte w) a.cpu.external z.cpu.external ∧ z.cpu.GPR[0] = 0

theorem FreshTrapVisit.atUser {t : Nat} {z : PlatformState}
    (h : FreshTrapVisit w e sig v ret entry sp l f t z) : UserRun.AtUser w sig t v z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ready,cond,_⟩ := h
  exact ⟨ready,cond⟩

end Kernel.Proofs.Direct.RunGuardCold
