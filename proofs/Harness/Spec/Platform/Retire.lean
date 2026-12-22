import Harness.Spec.Platform.Bus

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Device
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement

variable {e : PlatformEnv} {b : Bus} {s t : PlatformState} {o : StepObs}

def processor (e : PlatformEnv) (s : PlatformState) :=
  letI : Bindings := mkStepBindings e.staticBindings s.tsc
  cpuStep e s

def memory (e : PlatformEnv) (s : PlatformState) : Option Ram :=
  let res := (processor e s).1
  match res with
  | some (.next u) => some u.external
  | _ => none

def Agrees (b : Bus) (u : External) (m : Ram) (t : PlatformState) (o : StepObs) :=
  Attached t (react b u m).1 ∧ (react b u m).2 = visible o

def ReadsConfined (e : PlatformEnv) (s : PlatformState) : Prop :=
  ∀ {m other : Ram}, memory e s = some m →
    Nic.Agree s.nic.cfg other m →
    let u := e.nicInput s.stepNum
    let frame := e.rxFrames s.stepNum
    let io := Ena.applyBar0Writes s.nic.cfg s.nic.dev m u
    let io' := Ena.applyBar0Writes s.nic.cfg s.nic.dev other u
    let rx := Ena.deliverAsyncRx s.nic.cfg io.nic io.ram frame u
    let rx' := Ena.deliverAsyncRx s.nic.cfg io'.nic io'.ram frame u
    io'.nic = io.nic ∧ io'.mmioWrites = io.mmioWrites ∧ io'.txFrames = io.txFrames ∧
    io'.journal = io.journal ∧
    rx'.nic = rx.nic ∧ rx'.rxFrames = rx.rxFrames ∧ rx'.journal = rx.journal

theorem Attached.retired (a : Attached s b) {v : X86.State Ram}
    {rd : List PortReadEvent} {wr : List PortWriteEvent} {log : List Uart.Write}
    (step : retire e s v rd wr log = .next t o) :
    Agrees b (environment e b.index) v.external t o := by
  unfold retire at step
  unfold Platform.deviceJournal at step
  rw [a.nic, a.index, a.cursor] at step
  cases step
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩

theorem Attached.one (a : Attached s b) (step : Platform.step e s = .next t o) :
    ∃ m, memory e s = some m ∧ Agrees b (environment e b.index) m t o := by
  unfold Platform.step at step
  unfold memory processor
  dsimp only at step ⊢
  cases raw : (processor e s).1 with
  | none =>
    unfold processor at raw
    simp only [raw] at step
    contradiction
  | some result =>
    unfold processor at raw
    simp only [raw] at step ⊢
    cases result with
    | next v => exact ⟨v.external, rfl, a.retired step⟩
    | ended flag v => cases flag <;> contradiction
    | failed _ _ => contradiction

theorem Attached.replay (a : Attached s b) (step : Platform.step e s = .next t o)
    (reads : ReadsConfined e s)
    {xs : Stores} (cpu : ∀ m, memory e s = some m →
      Nic.Agree b.cfg (applyStores b.ram xs) m) :
    Attached t (advance b (environment e b.index) xs).1 ∧
    (advance b (environment e b.index) xs).2 = visible o := by
  obtain ⟨m, found, ok⟩ := a.one step
  have h := reads found (by rw [a.nic]; exact cpu m found)
  rw [a.nic, a.index] at h
  dsimp only at h
  have hreq : react b ⟨e.nicInput b.index, e.rxFrames b.index⟩ (applyStores b.ram xs) =
      react b ⟨e.nicInput b.index, e.rxFrames b.index⟩ m :=
    react_of_reads (b := b) (u := ⟨e.nicInput b.index, e.rxFrames b.index⟩)
      (x := applyStores b.ram xs) (y := m) (cpu m found) h
  unfold Agrees environment at ok
  unfold advance environment
  rw [hreq]
  exact ok

end JobChannel.HTTPS.Agent.Device
