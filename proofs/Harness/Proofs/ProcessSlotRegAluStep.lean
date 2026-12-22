import Harness.Proofs.ProcessSlotCore
import Harness.Proofs.ProcessSlotRegAlu

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport.RegAlu
open X86 X86.Machine X86.Helpers X86Proofs
open X86.UserProcess (codeRange)
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin input bindAt)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

theorem readReg {σ τ : Type} [PhysicalMemory σ] [PhysicalMemory τ] {known : Nat → Bool}
    {s : X86.State σ} {u : X86.State τ} (h : RegAgree known s u)
    {n : Nat} (r : BitVec 5) (hr : r.toNat < 16) :
    (Operand.reg (n := n) r).read s = (Operand.reg (n := n) r).read u := by
  have g := h.gpr ⟨r.toNat,hr⟩
  unfold Operand.read
  simp only [gprIndex, Fin.getElem_fin]
  rw [g]

def shared (keepCF : Bool) (known : Nat → Bool) (E : Effect) : Effect :=
  if keepCF && !known 0 then
    { E with flags := E.flags.map fun f => { f with CF := none } }
  else E

private theorem sharedHolds {σ : Type} [PhysicalMemory σ] [MemoryLayout σ] {s t : X86.State σ}
    {E : Effect} (h : E.Holds s t) (keepCF : Bool) (known : Nat → Bool) :
    (shared keepCF known E).Holds s t := by
  unfold shared
  split
  · obtain ⟨r,w,f⟩ := E
    cases f with
    | none => exact h
    | some f => exact ⟨h.rip,h.writes,⟨trivial,h.flags.2⟩,h.agrees⟩
  · exact h

inductive Writes : List Write → Prop where
  | cmp : Writes []
  | reg {r : BitVec 5} {v : BitVec 64} (hr : r.toNat < 16) :
      Writes [⟨(Operand.reg r : Operand 64),v⟩]

private theorem Writes.simple {ws : List Write} (h : Writes ws) :
    (∀ w ∈ ws, SimpleWrite w) ∧ (∀ w ∈ ws, w.component.isMem = false) := by
  cases h with
  | cmp => simp
  | reg hr =>
    refine ⟨?_,?_⟩ <;> intro w m <;> simp only [List.mem_singleton] at m <;> subst m
    · exact ⟨rfl,hr⟩
    · rfl

abbrev Operation := ∀ {σ : Type} [PhysicalMemory σ], BitVec 64 → X86.State σ → Effect

structure Rule (bytes : List UInt8) (keepCF readsCF : Bool) (op : Operation) : Prop where
  guest : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] (ip : BitVec 64),
    StepEffect (σ := σ) (fun s => s.RIP = ip) (codeRange ip bytes) (op ip)
  bus : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] (ip : BitVec 64),
    Kernel.Proofs.Direct.UserStepBus.ArmedEffect (σ := σ) (fun s => s.RIP = ip) (codeRange ip bytes) (op ip)
  shape : ∀ (ip : BitVec 64) (u : Kernel.Proofs.Direct.BusCpu),
    Writes (op ip u).writes ∧ ∃ f, (op ip u).flags = some (.ofStatusFlags f)
  same : ∀ {σ τ : Type} [PhysicalMemory σ] [PhysicalMemory τ] {known : Nat → Bool}
    {s : X86.State σ} {u : X86.State τ} (ip : BitVec 64), RegAgree known s u →
    (readsCF = true → known 0 = true) →
    shared keepCF known (op ip s) = shared keepCF known (op ip u)

def Certified (bytes : List UInt8) (keepCF : Bool) (readsCF : Bool := false) : Prop :=
  ∃ op : Operation, Rule bytes keepCF readsCF (@op)

private theorem sharedFlags {E : Effect} {f : StatusFlags}
    (h : E.flags = some (.ofStatusFlags f)) (keepCF : Bool) (known : Nat → Bool) :
    ∀ i, Tracked (regAluFlags keepCF known) i →
      after known (shared keepCF known E) i = true := by
  rintro i ⟨bit,k⟩
  simp only [flagBits, List.mem_cons, List.mem_nil_iff, or_false] at bit
  rcases bit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · cases keepCF <;> cases hc : known 0 <;>
      simp [after, shared, h, hc, flagOutcome, regAluFlags, StatusFlagsOutcome.ofStatusFlags] at k ⊢
  · unfold shared; split <;> simp [after, h, flagOutcome, StatusFlagsOutcome.ofStatusFlags]
  · unfold shared; split <;> simp [after, h, flagOutcome, StatusFlagsOutcome.ofStatusFlags]
  · unfold shared; split <;> simp [after, h, flagOutcome, StatusFlagsOutcome.ofStatusFlags]
  · unfold shared; split <;> simp [after, h, flagOutcome, StatusFlagsOutcome.ofStatusFlags]
  · exact k
  · unfold shared; split <;> simp [after, h, flagOutcome, StatusFlagsOutcome.ofStatusFlags]

theorem Certified.step {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    {bytes : List UInt8} {keepCF readsCF : Bool} (rule : Certified bytes keepCF readsCF)
    (carry : readsCF = true → known 0 = true)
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
    (code : CodeAt s bytes) (gstep : stepTo s t) :
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p (regAluFlags keepCF known) t (traceWith e sig b (j+1)) := by
  obtain ⟨op,h⟩ := rule
  let x := steppedWith e sig b j
  have rb : RegAgree known s (input e x) := (agree.raise (sig j)).regs.bus _
  obtain ⟨writes,f,hf⟩ := h.shape s.RIP (input e x)
  have ws : Writes (shared keepCF known (op s.RIP (input e x))).writes := by
    unfold shared; split <;> exact writes
  have out := formStep (guest := guest) (home := home) (live := live) (bytes := bytes)
    (w := w) (e := e) (sig := sig) (b := b) (j := j) (p := p) (s := s) (t := t) (known := known)
    (preG := fun u => u.RIP = s.RIP) (preP := fun u => u.RIP = s.RIP)
    (effG := fun u => shared keepCF known (op s.RIP u))
    (effP := fun u => shared keepCF known (op s.RIP u))
    (by
      intro u hu hc hp
      obtain ⟨v,g,r,effect⟩ := h.guest s.RIP u hu hc hp
      exact ⟨v,g,r,sharedHolds effect keepCF known⟩)
    (by
      letI : Bindings := bindAt e x
      letI := Kernel.Proofs.Direct.UserStepBus.userFetchModel live p
      show Kernel.Proofs.Direct.UserStepBus.ArmedEffect (σ := Uart.Bus)
        (fun u => u.RIP = s.RIP) (codeRange s.RIP bytes)
        (fun u => shared keepCF known (op s.RIP u))
      intro u hu hc hp
      obtain ⟨v,g,r,effect⟩ := h.bus s.RIP u hu hc hp
      exact ⟨v,g,r,@sharedHolds Uart.Bus _ (Kernel.Proofs.Direct.UserStepBus.userLayout live p)
        _ _ _ effect keepCF known⟩)
    rfl rb.rip.symm (h.same s.RIP rb carry) ws.simple.1 ws.simple.2
    boot cov user step event clear mapped ready agree code gstep
  obtain ⟨user',clear',root,mapped',ag⟩ := out
  refine ⟨user',clear',root,mapped',⟨?_,ag.bytes⟩⟩
  exact ⟨ag.regs.rip,ag.regs.gpr,fun i hi =>
    ag.regs.flags i ⟨hi.1,sharedFlags hf keepCF known i hi⟩,ag.regs.xmm,ag.regs.mxcsr⟩

end Harness.Proofs.ProcessSlotTransport.RegAlu
