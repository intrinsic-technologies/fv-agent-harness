import Harness.Proofs.ProcessToolsSample
import Harness.Proofs.SpecBridge.Controller
import Kernel.Proofs.ProcessSwitchInterrupt

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView (User Next Call)
open JobChannel.Startup JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace Harness.Spec.Runtime
open Harness.Proofs.ProcessSlotTransport
open Harness.Proofs.SpecBridge.Controller (slotReadyToStep_iff)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

abbrev Forms := ∀ {a : Window.Home} {live : Window.Present},
  Bindings → Bindings → (Nat → Bool) → Virtual.Cpu a live → List UInt8 → (Nat → Bool) → Prop

def SiteForms (forms : Forms) : Prop :=
  ∀ (phys : Bindings) (i : Nat), ordinaryAt i = true →
    ∀ s : CPU, s.RIP = pcAt i → Access i s →
    ∃ next, forms Slot3.profile phys (liveIn i).getLsbD s (rawAt i) next ∧
      ∀ b, (liveOut i).getLsbD b = true → next b = true

variable {r : KernelRun} {k n j l : Nat} {p : Fin 16} {s t : CPU} {forms : Forms}

private theorem toolsReady (u : CPU) (ok : ReadyToStep u) :
    @Harness.Spec.Controller.SlotReadyToStep Slot3.profile home pages u :=
  (@slotReadyToStep_iff Slot3.profile home pages u).mpr ok

private theorem Sample.before (h : Sample r j p s) {i : Nat}
    (ip : s.RIP = pcAt i) (ok : ordinaryAt i = true) :
    Agree p (liveIn i).getLsbD s (r.state j) := by
  have eq := h.equal
  rw [knownAt,ip,needed_at ok] at eq
  exact eq

private theorem Sample.after {i : Nat} {next : Nat → Bool}
    (user : User r.state j p)
    (root : (r.state j).cpu.CR3 = c6iMetalLayout.slotPml4 p)
    (window : WindowMapped pages p (r.state j).cpu.external)
    (ready : ReadyToStep t) (eq : Agree p next t (r.state j))
    (mask : ∀ b, (liveOut i).getLsbD b = true → next b = true)
    (flow : Enough (liveOut i) (needed t.RIP)) :
    Sample r j p t :=
  ⟨user,root,window_mappings window,ready,
    eq.mono (k' := knownAt t) (fun b on => mask b (flow.bit (i := b) on))⟩

private theorem ordinary_miss (h : User r.state (j+1) p) : ¬ Call large r.state p j := by
  intro call
  exact (by decide : (3 : Int) ≠ 0) (h.1.symm.trans call.2.2.1)

private def Arrived (r : KernelRun) (j : Nat) (p : Fin 16) (t : CPU) (next : Nat → Bool) : Prop :=
  User r.state (j+1) p ∧ ExecClear (r.state (j+1)).cpu ∧
    (r.state (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped pages p (r.state (j+1)).cpu.external ∧ Agree p next t (r.state (j+1))

private theorem transport (sim : SlotTransportFor forms)
    (cov : r.Covered (j+1)) (h : Sample r j p s)
    (actual : ProcessView.UserStep r.env r.signals r.state p j)
    (event : (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .No_Event ∨
      (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .Interrupt_Event)
    (maskIF : Kernel.Spec.Guarantees.interruptFlag (steppedWith r.env r.signals r.initial j).cpu = 0)
    (clear : ExecClear (r.state j).cpu)
    (known next : Nat → Bool) (bytes : List UInt8)
    (prior : Agree p known s (r.state j))
    (form : forms Slot3.profile (mkStepBindings r.env.staticBindings
      (steppedWith r.env r.signals r.initial j).tsc) known s bytes next)
    (code : CodeAt s bytes)
    (step : @ToolsTrace.Step (Virtual.Slot home pages) inferInstance Slot3.profile
      (@Virtual.walk home pages Slot3.profile) (@Virtual.delivery home pages Slot3.profile)
      inferInstance s t)
    (ready : ReadyToStep t) :
    Arrived r j p t next :=
  sim Slot3.profile r.world r.env r.signals r.initial j p home pages r.boot
    s t bytes known next cov h.user actual event maskIF clear h.root h.maps.window
    (toolsReady s h.ready) prior form code step.next (toolsReady t ready)

private theorem Arrived.finish {next : Nat → Bool} {i : Nat}
    (moved : Arrived r j p t next) (ready : ReadyToStep t)
    (mask : ∀ b, (liveOut i).getLsbD b = true → next b = true)
    (flow : Enough (liveOut i) (needed t.RIP)) :
    Sample r (j+1) p t ∧ ExecClear (r.state (j+1)).cpu ∧ ¬ Call large r.state p j := by
  exact ⟨Sample.after (r := r) (j := j+1) (p := p) (t := t) (next := next) (i := i)
    moved.1 moved.2.2.1 moved.2.2.2.1 ready moved.2.2.2.2 mask flow,moved.2.1,
    ordinary_miss (r := r) (p := p) (j := j) moved.1⟩

private theorem Sample.chosen (sim : SlotTransportFor forms) (sites : SiteForms forms)
    (cov : r.Covered (j+1)) (h : Sample r j p s)
    (actual : ProcessView.UserStep r.env r.signals r.state p j)
    (event : (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .No_Event ∨
      (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .Interrupt_Event)
    (maskIF : Kernel.Spec.Guarantees.interruptFlag (steppedWith r.env r.signals r.initial j).cpu = 0)
    (clear : ExecClear (r.state j).cpu)
    (step : ToolsTrace.Step s t) (ready : ReadyToStep t) (i : Nat) (ok : ordinaryAt i = true)
    (ip : s.RIP = pcAt i) (code : CodeAt s (rawAt i)) (access : Access i s)
    (flow : Enough (liveOut i) (needed t.RIP)) :
    Sample r (j+1) p t ∧ ExecClear (r.state (j+1)).cpu ∧ ¬ Call large r.state p j := by
  let phys := mkStepBindings r.env.staticBindings (steppedWith r.env r.signals r.initial j).tsc
  obtain ⟨next,form,mask⟩ := sites phys i ok s ip access
  have moved := transport (forms := forms) (r := r) (j := j) (p := p) (s := s) (t := t)
    sim cov h actual event maskIF clear (liveIn i).getLsbD next (rawAt i)
    (h.before ip ok) form code step ready
  exact moved.finish (i := i) ready mask flow

theorem Sample.advance (sim : SlotTransportFor forms) (sites : SiteForms forms)
    (cov : r.Covered (j+1)) (h : Sample r j p s)
    (actual : ProcessView.UserStep r.env r.signals r.state p j)
    (event : (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .No_Event ∨
      (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .Interrupt_Event)
    (maskIF : Kernel.Spec.Guarantees.interruptFlag (steppedWith r.env r.signals r.initial j).cpu = 0)
    (clear : ExecClear (r.state j).cpu) (step : ToolsTrace.Step s t) :
    Sample r (j+1) p t ∧ ExecClear (r.state (j+1)).cpu ∧ ¬ Call large r.state p j := by
  have site := ToolsTrace.Step.operand (a := home) (pages := pages) (s := s) (t := t) step h.ready
  apply site.2.elim
  intro i info
  exact h.chosen (forms := forms) sim sites cov actual event maskIF clear step site.1 i
    info.1 info.2.1 info.2.2.1 info.2.2.2.1 info.2.2.2.2

theorem Sample.nextTime (h : Sample r (j+1) p s) (next : Next r.state p j l) :
    l = j+1 :=
  Nat.le_antisymm (Nat.le_of_not_gt (fun lt => next.away _ (Nat.lt_succ_self _) lt h.user))
    next.order

theorem Sample.stutter (pin : Kernel.Proofs.Direct.pin = large) (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (h : Sample r j p s) (next : Next r.state p j l)
    (clear : ExecClear (r.state j).cpu)
    (del : NmiDeliveredAt r.env r.signals r.initial j) (priv : (r.state (j+1)).cpu.CPL = 0) :
    Sample r l p s ∧ ExecClear (r.state l).cpu ∧ ¬ Call large r.state p j := by
  have now := cov.mono (show j+1 ≤ k+n from Nat.le_trans next.order hi)
  have miss := no_call_nmi (p := p) kernel now del
  have hb : Booted Kernel.Proofs.Direct.pin r.world r.env r.initial := by
    rw [pin]
    exact r.boot
  have miss' : ¬ Call Kernel.Proofs.Direct.pin r.state p j := by
    rw [pin]
    exact miss
  have delay : j+1 < l := by
    apply Nat.lt_of_le_of_ne next.order
    intro eq
    change j+1 = l at eq
    rw [eq] at priv
    exact (by decide : (3 : Int) ≠ 0) (next.stop.1.symm.trans priv)
  have low := Nat.le_trans lo (Nat.le_of_lt next.order)
  rcases pv.resume p j l lo hi next with short | ⟨_,_,regs,_,keep⟩ | ⟨call,_⟩
  · omega
  · obtain ⟨⟨mov,debug,rep⟩,same⟩ := Kernel.Proofs.Direct.ProcessSwitch.interruptClear
      hb (cov.mono hi) next delay miss' ⟨clear.repeatClear,clear.movss⟩
    change (r.state l).cpu.RFLAGS = (r.state j).cpu.RFLAGS at same
    have post : ExecClear (r.state l).cpu :=
      { movss := mov
        singleStep := debug
        tf := by rw [same]; exact clear.tf
        rf := by rw [same]; exact clear.rf
        repeatClear := rep }
    exact ⟨h.interrupt next.stop (pv.root p l low hi next.stop) regs keep,post,miss⟩
  · exact (miss call).elim

structure Active (r : KernelRun) (j : Nat) (p : Fin 16) (s : CPU) : Prop extends Sample r j p s where
  clear : ExecClear (r.state j).cpu

def Follows (r : KernelRun) (k n : Nat) (p : Fin 16) : Prop :=
  ∀ j, k ≤ j → j < k+n → ∀ s t, Active r j p s → ToolsTrace.Step s t →
    ¬ Call large r.state p j ∧
      ∀ l, l ≤ k+n → Next r.state p j l → Active r l p s ∨ Active r l p t

end JobChannel.HTTPS.Agent.ProcessTools
