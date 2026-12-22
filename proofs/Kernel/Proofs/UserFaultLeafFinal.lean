import Kernel.Proofs.UserFaultLeafBad
import Kernel.Proofs.UserFaultSurvivorSaved
import Kernel.Proofs.RoleLoaderFaultFreshStrong

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Trap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b : PlatformState}

theorem afterPausesPhys {P : Check} {R : Resume.Post} (handler : Handler w e sig)
    (h : Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Segments b)
    (text : inText b.cpu.RIP) (no : Registry.PC.skip b) (away : b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (check : ∀ k a c o, Edge e sig k a c o → Interruption w e sig k a c o → RunControl a →
      Registry.PC.skip a → a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc → P k a c o)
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
    have awayA : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
      rw [ip]
      exact away
    have awayD : d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
      rw [p.trip.delivery.rip]
      decide
    have det : Resume.Detour e sig P k a (k+2) c :=
      p.trip.detour
        (check _ _ _ _ p.trip.enter (.enter p) ⟨fun _ => ip.symm ▸ text,ha.masked⟩ noA awayA)
        (check _ _ _ _ p.trip.leave (.leave p) (FaultDispatch.Journal.mid p) noD awayD)
    exact ⟨_,c,det,⟨path.trans p.detour.span,p.ready,p.backing ba,p.segments,
      kept.trans p.kept,data.trans p.data,cache.trans p.caches,mt.trans p.matchesView,
      hf.trans p.trip.restore.frame⟩,p.consumes⟩

end Kernel.Proofs.Direct.SlotModel.Trap

namespace Kernel.Proofs.Direct.SysTransition.FromTrap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel (Kept DataKept ReturnView Returned memoryStable)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {i : Fin 16} {x : View} {f : Addr}

theorem Context.sysretPhys (ctx : Context b) (he : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (system : UserState.System b.cpu)
    (image : UserState.Image b.cpu.external)
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i) (memory : UserRun.UserMemory b.cpu.external)
    (off : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0) (v : ReturnView x f)
    (mt : Matches x (view b)) :
    Resume.PlanCost e sig (fun k a c o => SysretTick w e sig i f k a c o ∧ RunGuardCold.FaultInstallEffect e sig k a c o) 1 k b (fun _ c => Returned w b i x f c) := by
  have pc : b.cpu.RIP = 0x207159 := mt.pc.trans v.pc
  have text : inText b.cpu.RIP := by
    rw [pc]
    exact encoded_sysret.1
  have no : Registry.PC.skip b := by
    unfold Registry.PC.skip
    rw [pc]
    decide
  refine SlotModel.Trap.afterPausesPhys (SlotModel.Trap.handler he) h memory.trap ctx.segments
    text no (by rw [pc]; decide) (fun _ _ _ _ _ pause ctl skip away =>
      ⟨⟨.pause pause,ctl,SlotModel.FaultDispatch.PrepCleanup.pauseKept pause,skip⟩,
        .pause h.world pause away⟩) ?_
  intro j a _ path ha _ _ kept data caches m hf clear
  have mx := path.fold (fun _ t => t.cpu.MXCSR = b.cpu.MXCSR) rfl
    (fun _ _ _ _ eq _ p => p.mxcsr.trans eq)
  have pt : Frame BootPT.area b.cpu.external a.cpu.external :=
    m.ordinary.mem.mono fun _ hp => Direct.Inputs.tables hp
  have state := ctx.transfer caches data
  have q := state.returnAt ha clear (system.transfer kept.regs) (ha.image image pt)
    (kept.root.trans root) v (mt.trans m.ordinary)
  have apc : a.cpu.RIP = 0x207159 := m.ordinary.pc.trans pc
  have aSkip : Registry.PC.skip a := by
    unfold Registry.PC.skip
    rw [apc]
    decide
  have st : Frame (Resume.StableByte w) a.cpu.external
      (resumed e (raiseSignal (sig j) a)).cpu.external := by
    rw [← (raised_fields (sig j) a).2.2.2.2.1]
    exact q.serviced.frame.mono fun _ hp => hp.2
  exact ⟨_,_,q.serviced.exactStep,⟨⟨.sysret ha q,⟨fun _ => apc.symm ▸ encoded_sysret.1,ha.masked⟩,
      st.mono fun _ hp => Direct.Inputs.stable ha.world (Registry.PC.Journal.kept_input hp),aSkip⟩,
      .clean ha clear (by rw [apc]; decide) st (by rw [q.bus.stores]; rfl)⟩,
    q.returned state memory data mx off hf (mt.trans m.ordinary),fun p => p⟩

theorem sysretUserPhys (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Trap.Selected w e i b)
    (ctx : Context b) (v : ReturnView x f) (mt : Matches x (view b))
    (data : UserAccess.OrdinaryData b.cpu) (mx : FxState.ValidMXCSR b.cpu.MXCSR)
    (prior : UserRun.Prior sig k b) (gdt : WordAt b.cpu.external 0x1200018 0x00cf13000000ffff) :
    Resume.PlanCost e sig (fun k a c o => SysretTick w e sig i f k a c o ∧ RunGuardCold.FaultInstallEffect e sig k a c o) 1 k b (fun j c =>
      Returned w b i x f c ∧ UserRun.AtUser w sig j i c) := by
  have p := ctx.sysretPhys (sig := sig) (k := k) he sel.ready sel.system sel.image sel.root
    sel.memory sel.off v mt
  apply p.history.weaken
  rintro j c ⟨path,_,out⟩
  refine ⟨out,out.ready data,out.conditions sel.ready.world mx ?_ gdt⟩
  exact path.fold (UserRun.Prior sig) prior fun _ _ _ _ prev _ step =>
    SlotModel.SysTransition.TrapExitStep.prior (.inr step.1.step) prev

end Kernel.Proofs.Direct.SysTransition.FromTrap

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

def IretPhys (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => IretTickStrong w e sig k a c o ∧ RunGuardCold.FaultInstallEffect e sig k a c o ∧
    (SlotModel.Trap.Checked w e sig k a c o ∨
      ∃ t, Kernel.Proofs.Direct.InterruptReplay.Uniform e (raiseSignal (sig k) a) t)

end Kernel.Proofs.Direct.KeyHandoff
