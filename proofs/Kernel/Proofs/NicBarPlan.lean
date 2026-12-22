import Kernel.Proofs.NicBarLive
import Kernel.Proofs.NicExecLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k : Nat}
  {a b c d : PlatformState} {o u : StepObs} {p pc next base : Addr}
  {r : BitVec 5} {off : Nat} {src : Source}

theorem presentAfterNmi (trip : Nmi.LiveRoundTrip w e sig i b d c o u)
    (away : ¬ NmiFrameBytes awsInterruptProfile p) (pre : (peek b.cpu.external p).isSome) :
    (peek c.cpu.external p).isSome := by
  have save := Nmi.enter_frame e (raiseSignal (sig i) b)
  rw [(raised_fields (sig i) b).2.2.2.2.1] at save
  have ret : (Nmi.restoreCpu e sig i b d).external.ram = d.cpu.external :=
    (raised_fields (sig (i+1)) d).2.2.2.2.1
  apply servicePresent trip.uniformLeave.1 trip.leave.exactStep
  rw [ret]
  apply servicePresent trip.uniformEnter.1 trip.enter.exactStep
  change (peek (Nmi.enter (input e (raiseSignal (sig i) b))).external.ram p).isSome
  rw [save p away]
  exact pre

theorem Ready.resume (h : Ready w e b) (trip : Nmi.LiveRoundTrip w e sig i b d c o u) :
    Ready w e c := by
  have tables : Frame BootPT.area b.cpu.external c.cpu.external :=
    (Live.resumeMatches trip).mem.mono fun _ hp => Inputs.tables hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sys⟩ := trip.trip.restore.resumes
  refine ⟨h.toReady.resume trip,sys.2.1.trans h.root,h.boot.frame tables,h.slots.frame tables,?_,?_⟩
  · intro p lo hi
    refine presentAfterNmi trip ?_ (h.backed p lo hi)
    rw [InterruptFrame.inside]
    omega
  · intro p hp
    refine presentAfterNmi trip ?_ (h.dmaBacked p hp)
    have := hp.bounds
    rw [InterruptFrame.inside]
    omega

inductive Interruption (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Nat → PlatformState → PlatformState → StepObs → Prop where
  | enter {i : Nat} {b d c : PlatformState} {o u : StepObs} :
      Live.Ready w e b → Nmi.LiveRoundTrip w e sig i b d c o u → Interruption w e sig i b d o
  | leave {i : Nat} {b d c : PlatformState} {o u : StepObs} :
      Nmi.LiveRoundTrip w e sig i b d c o u → Interruption w e sig (i+1) d c u

theorem Interruption.quiet (h : Interruption w e sig i b c o) : NicExec.Quiet w e sig i b c o := by
  cases h with
  | enter ready trip => exact .enter ready trip
  | leave trip => exact .leave trip

theorem Interruption.tracked (h : Interruption w e sig i b c o) : Live.Tracked w e sig i b c o :=
  h.quiet.tracked

theorem Interruption.retired (h : Interruption w e sig i b c o) :
    ∃ t : BusCpu, BusStep e (raiseSignal (sig i) b) t ∧
      Frame (fun p => ¬ NmiFrameBytes awsInterruptProfile p) b.cpu.external t.external.ram := by
  cases h with
  | enter _ trip =>
    have save := Nmi.enter_frame e (raiseSignal (sig i) b)
    rw [(raised_fields (sig i) b).2.2.2.2.1] at save
    exact ⟨_,trip.uniformEnter.1,save⟩
  | @leave j x _ _ _ _ trip =>
    refine ⟨_,trip.uniformLeave.1,?_⟩
    have ret : (Nmi.restoreCpu e sig j x b).external.ram = b.cpu.external :=
      (raised_fields (sig (j+1)) b).2.2.2.2.1
    rw [ret]
    exact Frame.refl _

structure Retirement (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (next : Addr) (off : Nat) (src : Source) (i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  before : Ready w e b
  clear : ¬ Resume.Pending (raiseSignal (sig i) b)
  site : ∃ pc r base, At pc next r base off src ∧ b.cpu.RIP = pc ∧ (view b).reg r = base
  bus : ∃ t, Issued w e (raiseSignal (sig i) b) t next off src ∧
    c = (complete e (raiseSignal (sig i) b) t).1 ∧ o = (complete e (raiseSignal (sig i) b) t).2

def Checked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i b c o => Interruption w e sig i b c o ∨ ∃ next off src, Retirement w e sig next off src i b c o

structure Result (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (next : Addr) (off : Nat) (src : Source) (i : Nat) (b : PlatformState) (j : Nat)
    (c : PlatformState) : Prop where
  ready : Ready w e c
  pc : c.cpu.RIP = next
  regs : c.cpu.GPR = b.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  last : ∃ k a o, j = k+1 ∧ Span e sig (Interruption w e sig) i b k a ∧
    Matches (view b) (view a) ∧ Frame (Resume.StableByte w) b.cpu.external a.cpu.external ∧
    Edge e sig k a c o ∧ Retirement w e sig next off src k a c o

theorem At.plan (site : At pc next r base off src) (he : EnvValid c6iMetalLayout e)
    (h : Ready w e b) (ip : b.cpu.RIP = pc) (reg : (view b).reg r = base) :
    Resume.PlanCost e sig (Checked w e sig) 1 i b (Result w e sig next off src i b) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Ready w e a ∧ Span e sig (Interruption w e sig) i b k a ∧
      Matches (view b) (view a) ∧ Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨h,.zero _ _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,path,mt,stable⟩ blocked
    let x := raiseSignal (sig k) a
    have hx := ha.raise (sig k)
    have clear : ¬ Resume.Pending x := fun p => blocked ⟨p,hx.cpu.free,hx.cpu.run.movss⟩
    have atPc : x.cpu.RIP = pc := (congrArg View.pc (view_raise (sig k) a)).trans (mt.pc.trans ip)
    have atReg : (view x).reg r = base := by
      rw [view_raise,View.reg,mt.regs]
      exact reg
    obtain ⟨t,issue⟩ := site.issue hx.toReady clear hx.root hx.boot hx.slots hx.backed atPc atReg
    have edge : Edge e sig k a (complete e x t).1 (complete e x t).2 := issue.step.retire
    have done : Retirement w e sig next off src k a (complete e x t).1 (complete e x t).2 :=
      ⟨ha,clear,⟨pc,r,base,site,mt.pc.trans ip,by rw [View.reg,mt.regs]; exact reg⟩,t,issue,rfl,rfl⟩
    have same : Matches (view b) (view x) := by rw [view_raise]; exact mt
    have ev : (complete e x t).1.cpu.Current_Event = x.cpu.Current_Event :=
      congrArg (·.Current_Event) issue.fixed
    refine ⟨_,_,edge,.inr ⟨next,off,src,done⟩,
      ⟨issue.ready hx,issue.raw.pc,?_,?_,k,a,_,rfl,path,mt,stable,edge,done⟩,
      fun pending => ev.symm.trans pending⟩
    · exact issue.raw.regs.trans same.regs
    · exact issue.raw.flags.trans same.flags
  · rintro k a _ _ ⟨ha,path,mt,stable⟩ go
    have atPc : a.cpu.RIP = pc := mt.pc.trans ip
    obtain ⟨d,c,o,u,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (atPc.symm ▸ site.text) ha.precise ha.dma ha.bar go
    have det : Resume.Detour e sig (Interruption w e sig) k a (k+2) c :=
      trip.trip.detour (.enter ha.toReady trip) (.leave trip)
    exact ⟨_,c,det.map (fun _ _ _ _ _ irq => .inl irq),⟨ha.resume trip,path.trans det.span,
      mt.trans (Live.resumeMatches trip),stable.trans trip.trip.restore.frame⟩,trip.consumes⟩

end Kernel.Proofs.Direct.NicBar
