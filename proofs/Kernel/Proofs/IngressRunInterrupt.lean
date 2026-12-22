import Kernel.Proofs.IngressRunControl
import Kernel.Proofs.RunNmiEntry

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {t u : BusCpu} {I : Invariant} {J : Strengthening}

theorem CpuEq.bus (h : CpuEq x y) (e f : PlatformEnv) :
    {input e x with external := (input f y).external} = input f y := by
  have eq := congrArg (fun z : X86.State Ram => ({z with external := (input f y).external} :
    BusCpu)) h
  exact eq

theorem CpuEq.push (h : CpuEq x y) (v : Uart.Bus) :
    InterruptFrame.pushed y.cpu v = InterruptFrame.pushed x.cpu v := by
  have eq := congrArg (fun z : X86.State Ram => InterruptFrame.pushed z v) h
  exact eq.symm.trans (InterruptFrame.pushed_with_ram x.cpu v y.cpu.external)

theorem CpuEq.entryTwin (h : CpuEq x y) (e f : PlatformEnv) (s : Option AsyncSignal)
    (cpu : {t with external := u.external} = u)
    (a : t.external = InterruptFrame.pushed (raiseSignal s x).cpu
      (input e (raiseSignal s x)).external)
    (d : u.external = InterruptFrame.pushed (raiseSignal s y).cpu
      (input f (raiseSignal s y)).external) :
    Twin x y t u ∧ Frame (NmiFrameBytes awsInterruptProfile) t.external.ram u.external.ram := by
  rw [(h.raise s).push] at d
  have frame : Frame (NmiFrameBytes awsInterruptProfile) t.external.ram u.external.ram := by
    rw [a,d]
    intro p hp
    exact (InterruptFrame.saved (raiseSignal s x).cpu (input f (raiseSignal s y)).external).agree
      (InterruptFrame.saved _ (input e (raiseSignal s x)).external) p hp
  refine ⟨⟨cpu,?_,?_,?_⟩,frame⟩
  · rw [a,d,InterruptFrame.quiet,InterruptFrame.quiet]
    rfl
  · have eq : t.external.storesRev.reverse = u.external.storesRev.reverse := by
      rw [a,d,InterruptFrame.chronological,InterruptFrame.chronological]
      rfl
    have rev := congrArg List.reverse eq
    rw [List.reverse_reverse,List.reverse_reverse] at rev
    exact rev
  · intro p
    by_cases hp : NmiFrameBytes awsInterruptProfile p
    · exact .inl (frame p hp).symm
    · rw [a,d]
      unfold RxPair.CpuByte
      rw [← (raised_fields s x).2.2.2.2.1,← (raised_fields s y).2.2.2.2.1]
      exact .inr ⟨InterruptFrame.frame (raiseSignal s x).cpu (input e (raiseSignal s x)).external p hp,
        InterruptFrame.frame (raiseSignal s x).cpu (input f (raiseSignal s y)).external p hp⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Context.entryEffects (h : Context I (Stage (Outside J)) w e rx sig b k x y)
    (same : CpuEq x y) (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u)
    (cpu : {t with external := u.external} = u)
    (a : t.external = InterruptFrame.pushed (raiseSignal (sig k) x).cpu
      (input e (raiseSignal (sig k) x)).external)
    (d : u.external = InterruptFrame.pushed (raiseSignal (sig k) y).cpu
      (input (withRx e rx) (raiseSignal (sig k) y)).external) :
    Effects (Stage (Outside J)) w e rx sig b k x y t u := by
  obtain ⟨twin,frame⟩ := same.entryTwin e (withRx e rx) (sig k) cpu a d
  refine h.twinAfter same left right twin ?_ (.inr frame)
  have pre' : PrivateBacked (raiseSignal (sig k) x).cpu.external := by
    rw [(raised_fields (sig k) x).2.2.2.2.1]
    exact pre
  rw [a]
  exact pre'.pushed _ _

theorem Context.runEntry (h : Context I (Stage (Outside J)) w e rx sig b k x y)
    (same : CpuEq x y) (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u)
    (a : t = RunNmi.enter (input e (raiseSignal (sig k) x)))
    (d : u = RunNmi.enter (input (withRx e rx) (raiseSignal (sig k) y))) :
    Effects (Stage (Outside J)) w e rx sig b k x y t u := by
  subst t u
  refine h.entryEffects same pre left right ?_ (RunNmi.enter_bus _ _) (RunNmi.enter_bus _ _)
  let v := RunNmi.enter (input (withRx e rx) (raiseSignal (sig k) y))
  have eq := congrArg (fun z : BusCpu => {RunNmi.enter z with external := v.external})
    ((same.raise (sig k)).bus e (withRx e rx))
  exact eq

theorem Context.liveEntry (h : Context I (Stage (Outside J)) w e rx sig b k x y)
    (same : CpuEq x y) (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u)
    (a : t = Nmi.enter (input e (raiseSignal (sig k) x)))
    (d : u = Nmi.enter (input (withRx e rx) (raiseSignal (sig k) y))) :
    Effects (Stage (Outside J)) w e rx sig b k x y t u := by
  subst t u
  refine h.entryEffects same pre left right ?_ (Nmi.enter_bus _ _) (Nmi.enter_bus _ _)
  let v := Nmi.enter (input (withRx e rx) (raiseSignal (sig k) y))
  have eq := congrArg (fun z : BusCpu => {Nmi.enter z with external := v.external})
    ((same.raise (sig k)).bus e (withRx e rx))
  exact eq

end Kernel.Proofs.Direct.RunIngress
