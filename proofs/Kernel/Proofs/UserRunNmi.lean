import Kernel.Proofs.UserRunOutcome
import Kernel.Proofs.UserRunDispatch
import Kernel.Proofs.RunNmiEntry
import Kernel.Proofs.RunNmiAccess
import Kernel.Proofs.UserInstrReplay

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a c : PlatformState} {i : Fin 16} {m n : Ram} {p : Addr}

theorem nmi_read (hp : RunNmi.Visible i p) : UserInstr.ReadSet i p := by
  rcases hp with boot | slot | desc
  · exact .inr (.inl ⟨boot.area,fun ⟨j,_,hit⟩ => (BootPT.slot_disjoint j hit).1 boot⟩)
  · have page := UserState.PageReads.slot slot
    exact .inr (.inl ⟨page.1,fun ⟨j,ne,hit⟩ => page.2 j ne hit⟩)
  · exact .inr (.inr desc)

theorem nmi_frame (view : UserInstr.Visible i m n) : Frame (RunNmi.Visible i) m n :=
  fun _ hp => view.agree _ (nmi_read hp)

theorem nmi_bound (step : BusStep e a (RunNmi.enter (input e a))) : StoreBound i e a := by
  have allowed := perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
    (by decide) (by decide) (InterruptReplay.enter_stores a.cpu step (RunNmi.enter_bus e a))
  exact fun p v hit => .inr (.inr (allowed p v hit))

theorem nmi_cases (step : BusStep e a (RunNmi.enter (input e a)))
    (free : c.cpu.Event_Blocked.NMI_BLOCKED = false) :
    StoreCases i e a c (RunNmi.enter (input e a)) := by
  have allowed := perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
    (by decide) (by decide) (InterruptReplay.enter_stores a.cpu step (RunNmi.enter_bus e a))
  exact fun p v hit => .inr ⟨rfl,.inr ⟨⟨free,rfl⟩,allowed p v hit⟩⟩

theorem nmi_ports (e : PlatformEnv) (a : PlatformState) :
    NoPortIo (complete e a (RunNmi.enter (input e a))).2 := by
  have log : NoPort a.cpu.traceEventsRev (RunNmi.enter (input e a)).traceEventsRev :=
    ⟨["store","store","store","store","store","load","load","load","load"],rfl⟩
  exact log.empty

private theorem pushed_compare (i : Fin 16) (a : PlatformState) (e : PlatformEnv)
    (st : UInt8) (m : Ram) (t u : BusCpu)
    (cpu : {t with external := u.external} = u)
    (left : t.external = InterruptFrame.pushed a.cpu (input e a).external)
    (right : u.external = InterruptFrame.pushed a.cpu ⟨m,st,[],[]⟩) :
    Compared i t u a.cpu.external m := by
  let b : Uart.Bus := ⟨m,st,[],[]⟩
  have saved := (InterruptFrame.saved a.cpu (input e a).external).agree
    (InterruptFrame.saved a.cpu b)
  have f := InterruptFrame.frame a.cpu (input e a).external
  have g := InterruptFrame.frame a.cpu b
  refine ⟨⟨cpu,?_,?_,?_⟩,?_,?_⟩
  · rw [left,right,InterruptFrame.quiet,InterruptFrame.quiet]
    rfl
  · have logs : t.external.storesRev.reverse = u.external.storesRev.reverse := by
      rw [left,right,InterruptFrame.chronological,InterruptFrame.chronological]
      rfl
    simpa only [List.reverse_reverse] using congrArg List.reverse logs
  · intro p eq
    rw [left,right]
    by_cases hit : NmiFrameBytes awsInterruptProfile p
    · exact saved p hit
    · exact (f p hit).trans (eq.trans (g p hit).symm)
  · rw [right]
    exact g.mono fun _ hp => hp.2.2
  · intro p hit
    rw [left,right]
    exact .inl (saved p hit)

theorem nmi_alternate_bus (e : PlatformEnv) (a : PlatformState) (st : UInt8) (m : Ram) :
    (RunNmi.enter (UserInstr.swap (input e a) st m)).external =
      InterruptFrame.pushed a.cpu ⟨m,st,[],[]⟩ :=
  (Nmi.push_other (input e a) ⟨m,st,[],[]⟩).trans (Nmi.push_input e a _)

theorem nmi_compared (i : Fin 16) (a : PlatformState) (e : PlatformEnv) (st : UInt8) (m : Ram) :
    Compared i (RunNmi.enter (input e a)) (RunNmi.enter (UserInstr.swap (input e a) st m))
      a.cpu.external m :=
  pushed_compare i a e st m (RunNmi.enter (input e a)) (RunNmi.enter (UserInstr.swap (input e a) st m))
    rfl (RunNmi.enter_bus e a) (nmi_alternate_bus e a st m)

theorem of_nmi (hw : valid w) (take : TakeNmi (input e (raiseSignal (sig k) c)))
    (prior : Resume.Pending c → ∃ j < k, sig j = some .nmi)
    (step : BusStep e (raiseSignal (sig k) c) (RunNmi.enter (input e (raiseSignal (sig k) c))))
    (replay : ∀ st m, SameBacking m (raiseSignal (sig k) c).cpu.external →
      Frame (RunNmi.Visible i) (raiseSignal (sig k) c).cpu.external m →
      UserInstr.Alternate e (raiseSignal (sig k) c) st m
        (RunNmi.enter (UserInstr.swap (input e (raiseSignal (sig k) c)) st m))) :
    Retired w e sig k c i (RunNmi.enter (input e (raiseSignal (sig k) c))) := by
  let a := raiseSignal (sig k) c
  have free : c.cpu.Event_Blocked.NMI_BLOCKED = false := by
    rw [← (raised_fields (sig k) c).2.2.2.2.2.2.2.2.1]
    exact take.free
  have uart : (RunNmi.enter (input e a)).external.writesRev = [] := by
    rw [RunNmi.enter_bus,InterruptFrame.quiet]
    rfl
  refine ⟨step,RunNmi.enter_writes hw e i free (take.arrival prior),
    RunNmi.enter_masked e a,nmi_ports e a,uart,nmi_bound step,?_,nmi_cases step free⟩
  intro st m view
  exact ⟨_,replay st m view.1 (nmi_frame view),nmi_compared i a e st m⟩

end Kernel.Proofs.Direct.UserRun
