import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotCore

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport.RegLogic
open X86 X86.Machine X86.Helpers X86Proofs
open X86.UserProcess (CodeMap codeRange)
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin input bindAt BusCpu)
open Kernel.Proofs.Direct.UserStepBus (userFetchModel ArmedEffect)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

variable {known next : Nat → Bool}

def select (k : Nat → Bool) (f : StatusFlagsOutcome) : StatusFlagsOutcome :=
  ⟨if k 0 then f.CF else none, if k 2 then f.PF else none, if k 4 then f.AF else none,
   if k 6 then f.ZF else none, if k 7 then f.SF else none, if k 11 then f.OF else none⟩

def restrict (k : Nat → Bool) (e : Effect) : Effect :=
  {e with flags := e.flags.map (select k)}

private theorem allows {a : Option Bool} {b : Bool} (k : Bool) (h : FlagAllows a b) :
    FlagAllows (if k then a else none) b := by
  cases k
  · trivial
  · exact h

theorem restrict_holds {σ : Type} [PhysicalMemory σ] [MemoryLayout σ]
    {s t : X86.State σ} {e : Effect} (k : Nat → Bool) (h : e.Holds s t) :
    (restrict k e).Holds s t := by
  refine ⟨h.rip,h.writes,?_,?_⟩
  · have a := h.flags
    cases hf : e.flags with
    | none => simp only [restrict, Effect.FlagsHold, hf, Option.map_none]
    | some f =>
      simp only [Effect.FlagsHold, hf] at a
      simp only [restrict, Effect.FlagsHold, hf, Option.map_some]
      exact ⟨allows (k 0) a.1,allows (k 2) a.2.1,allows (k 4) a.2.2.1,
        allows (k 6) a.2.2.2.1,allows (k 7) a.2.2.2.2.1,allows (k 11) a.2.2.2.2.2⟩
  · rw [Effect.components_eq (e := restrict k e) (e' := e) rfl (by simp [restrict])]
    exact h.agrees

inductive Flags (known : Nat → Bool) :
    (Nat → Bool) → Option StatusFlagsOutcome → Option StatusFlagsOutcome → Prop where
  | keep : Flags known known none none
  | set {next : Nat → Bool} {g p : StatusFlagsOutcome}
      (df : next 10 = true → known 10 = true)
      (same : ∀ i, Tracked next i → i ≠ 10 →
        flagOutcome g i = flagOutcome p i ∧ (flagOutcome p i).isSome = true) :
      Flags known next (some g) (some p)

theorem Flags.equal {g p : Option StatusFlagsOutcome} (h : Flags known next g p) :
    g.map (select next) = p.map (select next) := by
  cases h with
  | keep => rfl
  | @set _ a b _ same =>
    have atBit (i : Nat) (hi : i ∈ flagBits) (hd : i ≠ 10) :
        (if next i then flagOutcome a i else none) =
        (if next i then flagOutcome b i else none) := by
      split
      · rename_i hk
        exact (same i ⟨hi,hk⟩ hd).1
      · rfl
    simp only [Option.map_some, Option.some.injEq, select, StatusFlagsOutcome.mk.injEq]
    exact ⟨atBit 0 (by decide) (by decide),atBit 2 (by decide) (by decide),
      atBit 4 (by decide) (by decide),atBit 6 (by decide) (by decide),
      atBit 7 (by decide) (by decide),atBit 11 (by decide) (by decide)⟩

theorem Flags.tracked {g : Option StatusFlagsOutcome} {e : Effect}
    (h : Flags known next g e.flags) (i : Nat) (hi : Tracked next i) :
    Tracked (after known (restrict next e)) i := by
  refine ⟨hi.1,?_⟩
  generalize he : e.flags = f at h
  unfold after restrict
  simp only [he]
  cases h with
  | keep => split <;> exact hi.2
  | @set _ a b df same =>
    by_cases d : i = 10
    · subst i
      exact df hi.2
    have yes := (same i hi d).2
    obtain ⟨bit,hk⟩ := hi
    simp only [flagBits, List.mem_cons, List.mem_nil_iff, or_false] at bit
    rcases bit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact absurd rfl d | simpa [d,select,flagOutcome,hk] using yes

structure Match (known next : Nat → Bool) (g p : Effect) : Prop where
  rip : g.rip = p.rip
  writes : g.writes = p.writes
  simple : ∀ w ∈ p.writes, SimpleWrite w
  noMem : ∀ w ∈ p.writes, w.component.isMem = false
  flags : Flags known next g.flags p.flags

theorem Match.equal {g p : Effect} (h : Match known next g p) :
    restrict next g = restrict next p := by
  unfold restrict
  rw [h.rip,h.writes,h.flags.equal]

theorem noWrite {ip : BitVec 64} {g p : Option StatusFlagsOutcome}
    (h : Flags known next g p) : Match known next ⟨ip,[],g⟩ ⟨ip,[],p⟩ :=
  ⟨rfl,rfl,by simp,by simp,h⟩

theorem writeReg {ip v : BitVec 64} {d : BitVec 5} {g p : Option StatusFlagsOutcome}
    (hd : d.toNat < 16) (h : Flags known next g p) :
    Match known next ⟨ip,[⟨.reg d,v⟩],g⟩ ⟨ip,[⟨.reg d,v⟩],p⟩ := by
  refine ⟨rfl,rfl,?_,?_,h⟩ <;> intro w hw <;> simp only [List.mem_singleton] at hw <;> subst w
  · exact ⟨rfl,hd⟩
  · rfl

theorem read {σ τ : Type} [PhysicalMemory σ] [PhysicalMemory τ]
    {s : X86.State σ} {u : X86.State τ} (h : RegAgree known s u) {n : Nat} (r : BitVec 5)
    (hr : r.toNat < 16) :
    (Operand.reg (n := n) r).read s = (Operand.reg (n := n) r).read u := by
  have hr' := h.gpr ⟨r.toNat,hr⟩
  unfold Operand.read
  simp only [gprIndex, Fin.getElem_fin]
  rw [hr']

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] {pre : X86.State σ → Prop} {code : CodeMap} {eff : X86.State σ → Effect}

private theorem restrictGuest (k : Nat → Bool) (run : StepEffect pre code eff) :
    StepEffect pre code (fun s => restrict k (eff s)) := by
  intro s ready bytes ok
  obtain ⟨t,step,afterStep,hold⟩ := run s ready bytes ok
  exact ⟨t,step,afterStep,restrict_holds k hold⟩

private theorem restrictArmed (k : Nat → Bool) (run : ArmedEffect pre code eff) :
    ArmedEffect pre code (fun s => restrict k (eff s)) := by
  intro s ready bytes ok
  obtain ⟨t,step,afterStep,hold⟩ := run s ready bytes ok
  exact ⟨t,step,afterStep,restrict_holds k hold⟩

end

variable {home : Window.Home} {live : Window.Present}

def Pair (known next : Nat → Bool) (s : Virtual.Cpu home live) (u : BusCpu)
    (bytes : List UInt8) : Prop :=
  ∃ (g : Virtual.Cpu home live → Effect) (f : BusCpu → Effect),
    (∀ [Bindings] [MemoryModel (Virtual.Slot home live)],
      StepEffect (fun v : Virtual.Cpu home live => v.RIP = s.RIP) (codeRange s.RIP bytes) g) ∧
    (∀ [Bindings] [MemoryModel Uart.Bus],
      ArmedEffect (fun v : BusCpu => v.RIP = s.RIP) (codeRange s.RIP bytes) f) ∧
    Match known next (g s) (f u)

theorem simulate [guest : Bindings] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live}
    {bytes : List UInt8}
    (run : Pair known next s (input e (steppedWith e sig b j)) bytes)
    (boot : Kernel.Spec.Guarantees.Booted pin w e b)
    (cov : CoveredPrefix e sig b (j+1))
    (user : User (traceWith e sig b) j p)
    (step : UserStep e sig (traceWith e sig b) p j)
    (event : (steppedWith e sig b j).cpu.Current_Event = .No_Event ∨
      (steppedWith e sig b j).cpu.Current_Event = .Interrupt_Event)
    (clear : ExecClear (traceWith e sig b j).cpu)
    (mapped : WindowMapped live p (traceWith e sig b j).cpu.external)
    (ready : Harness.Spec.Controller.SlotReadyToStep s)
    (agree : Agree p known s (traceWith e sig b j))
    (code : CodeAt s bytes)
    (gstep : Kernel.Spec.Machine.stepTo s t) :
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p next t (traceWith e sig b (j+1)) := by
  obtain ⟨g,f,gr,fr,paired⟩ := run
  have rb : RegAgree known s (input e (steppedWith e sig b j)) := (agree.raise (sig j)).regs.bus _
  have r := formStep (guest := guest) (home := home) (live := live) (bytes := bytes)
    (w := w) (e := e) (sig := sig) (b := b) (j := j) (p := p) (s := s) (t := t) (known := known)
    (preG := fun v => v.RIP = s.RIP) (preP := fun v => v.RIP = s.RIP)
    (effG := fun v => restrict next (g v)) (effP := fun v => restrict next (f v))
    (restrictGuest next gr)
    (by
      letI : Bindings := bindAt e (steppedWith e sig b j)
      letI := userFetchModel live p
      exact restrictArmed next fr)
    rfl rb.rip.symm paired.equal paired.simple paired.noMem boot cov user step event clear mapped
    ready agree code gstep
  obtain ⟨a,c,d,m,h⟩ := r
  exact ⟨a,c,d,m,⟨{ h.regs with flags := fun i hi => h.regs.flags i (paired.flags.tracked i hi) },
    h.bytes⟩⟩

end Harness.Proofs.ProcessSlotTransport.RegLogic
