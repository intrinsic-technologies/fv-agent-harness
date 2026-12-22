import Harness.Proofs.DriverBridge
import Harness.Proofs.BootBridge

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent
open Disclosure hiding sent
open JobChannel.Direct (counted distance)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {ρ σ : Type} {d : Device.Driver σ} {tls : Engine ρ AppInput}
  {z : ρ} {x : Session} {log : Pipes.Tape} {s : Device.PublicSchedule}

structure HarnessCompiledSession (d : Device.Driver σ) (tls : Engine ρ AppInput)
    (z : ρ) (x : Session) (log : Pipes.Tape) : Prop where
  ordinary : Low.Ordinary x.run
  boot : FirstCutBundle x.run x.start x.outcome
  steps : CompiledSeries x.run x.start log x.steps
  service : ServiceSteps x.run x.start x.steps x.edition x.trace log
  inputs : Device.Inputs d x.run x.start x.steps log (Privacy.pulses tls z x.tape)

theorem HarnessCompiledSession.compiled (h : HarnessCompiledSession d tls z x log) :
    CompiledRun x log := ⟨h.ordinary,h.boot.first,h.steps,h.service⟩

theorem endToEndComposition (h : HarnessCompiledSession d tls z x log)
    (image : x.run.world.elfController = Controller.Built.image x.edition) :
    (∀ i ≤ x.clock, Prefix d tls z x i) ∧
    (∀ i ≤ x.steps, ∀ lane,
      Pipes.sent x.run x.start i lane = Pipes.issued log i lane ∧
      Pipes.taken x.run x.start i lane = Pipes.acquired log i lane ∧
      Pipes.taken x.run x.start i lane <+: Pipes.sent x.run x.start i lane) ∧
    FirstCutBundle x.run x.start x.outcome ∧
    (∃ prelude, (∃ t, Gate.Steps (Core.start x.run x.start x.edition) t prelude) ∧
      (Core.Replay x.run x.start x.steps x.edition prelude log →
        ∀ server, Authenticated x.trace.receipts server → Integrity x server)) := by
  have run := h.compiled
  refine ⟨fun _ => (run.trial h.inputs).prefix h.ordinary.booted,?_,h.boot,run.ingress image⟩
  intro i le lane
  have cut := run.checked.cut le
  exact ⟨cut.issued_eq lane,cut.acquired_eq lane,(cut.frames.account lane).2.1⟩

private theorem locateByte {calls : List Harness.Call} {j : Nat} {v : UInt8}
    (found : (Harness.stream (calls.map Harness.Call.frame))[j]? = some v) :
    ∃ i c offset, calls[i]? = some c ∧
      j = (Harness.stream ((calls.take i).map Harness.Call.frame)).length + offset ∧
      c.frame.bytes[offset]? = some v := by
  induction calls generalizing j with
  | nil => exact nomatch found
  | cons c cs ih =>
    change (c.frame.bytes ++ Harness.stream (cs.map Harness.Call.frame))[j]? = some v at found
    rcases Nat.lt_or_ge j c.frame.bytes.length with lt | ge
    · rw [List.getElem?_append_left lt] at found
      exact ⟨0,c,j,rfl,(Nat.zero_add j).symm,found⟩
    · rw [List.getElem?_append_right ge] at found
      obtain ⟨i,call,offset,atCall,pos,byte⟩ := ih found
      refine ⟨i+1,call,offset,atCall,?_,byte⟩
      change j = (c.frame.bytes ++ Harness.stream ((cs.take i).map Harness.Call.frame)).length + offset
      rw [List.length_append]
      omega

theorem Integrity.commandByteOrigin {server : ProviderLog} (h : Integrity x server)
    (auth : Authenticated x.trace.receipts server) {j : Nat} {v : UInt8}
    (found : (Pipes.sent x.run x.start x.steps .command)[j]? = some v ∨
      (Pipes.taken x.run x.start x.steps .command)[j]? = some v) :
    ∃ i c offset, CameFrom x.run x.start x.steps x.app server i c ∧
      j = (Harness.stream (((offered (x.app.book x.steps).replies).take i).map
        Harness.Call.frame)).length + offset ∧ c.frame.bytes[offset]? = some v := by
  have bytes := h.agent.commands
  rw [HTTPS.planned,(Harness.Circuit.projected _).1] at bytes
  have protocol := h.protocol
  unfold Core.assurance at protocol
  have approved : Pipes.sent x.run x.start x.steps .command <+:
      Harness.stream ((offered (x.app.book x.steps).replies).map Harness.Call.frame) := by
    apply bytes.trans
    obtain ⟨tail,eq⟩ := protocol.commands.map Harness.Call.frame
    refine ⟨Harness.stream tail,?_⟩
    rw [← eq]
    simp only [Harness.stream,List.flatMap_append]
    rfl
  have atByte {xs ys : List UInt8} (pref : xs <+: ys) (vAt : xs[j]? = some v) :
      ys[j]? = some v := by
    obtain ⟨rest,eq⟩ := pref
    rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp vAt).choose,vAt]
  have onPipe := found.elim id (atByte (h.rings.account .command).2.1)
  obtain ⟨i,c,offset,idx,pos,byte⟩ := locateByte (atByte approved onPipe)
  exact ⟨i,c,offset,attribution h.flow h.protocol auth idx,pos,byte⟩

variable {zs : List ρ} {k n : Nat} {f g : ρ → Session}

def HarnessCompiledTrials (d : Device.Driver σ) (tls : Engine ρ AppInput) (coins : List ρ)
    (n : Nat) (f : ρ → Session) : Prop :=
  ∀ z ∈ coins, n ≤ (f z).clock ∧ ∃ log, HarnessCompiledSession d tls z (f z) log

theorem HarnessCompiledTrials.sampled (runs : HarnessCompiledTrials d tls zs n f) :
    Sampled d tls zs n f := by
  intro z mem
  obtain ⟨bound,_,run⟩ := runs z mem
  exact ⟨bound,run.compiled.trial run.inputs⟩

theorem endToEndPrivacy (left : HarnessCompiledTrials d tls zs n f)
    (right : HarnessCompiledTrials d tls zs n g)
    (sim : Engine ρ Shape) (test : Privacy.Observer) (le : k ≤ n) :
    Privacy.Authorized zs (inputs f k) ∧ Privacy.Authorized zs (inputs g k) ∧
    distance zs (test ∘ view f k) (test ∘ view g k) ≤
      cost zs tls sim (inputs f k) (Privacy.watch d test) +
      cost zs tls sim (inputs g k) (Privacy.watch d test) +
      counted zs (difference (inputs f k) (inputs g k)) := by
  cases zs with
  | nil => simp [Privacy.Authorized,distance,counted,JobChannel.Padded.Online.gap]
  | cons z zs =>
    obtain ⟨_,_,run⟩ := left z List.mem_cons_self
    exact workspaceConfidentiality run.ordinary.booted left.sampled right.sampled sim test le

theorem matchedShapeCount (same : ∀ z ∈ zs,
    (inputs f k z).map shape = (inputs g k z).map shape) :
    counted zs (difference (inputs f k) (inputs g k)) = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z mem
  obtain ⟨sample,ne⟩ := List.mem_filter.mp mem
  exact (of_decide_eq_true ne) (same z sample)

theorem matchedShapePrivacy (left : HarnessCompiledTrials d tls zs n f)
    (right : HarnessCompiledTrials d tls zs n g)
    (sim : Engine ρ Shape) (test : Privacy.Observer) (le : k ≤ n)
    (same : ∀ z ∈ zs, (inputs f k z).map shape = (inputs g k z).map shape) :
    distance zs (test ∘ view f k) (test ∘ view g k) ≤
      cost zs tls sim (inputs f k) (Privacy.watch d test) +
      cost zs tls sim (inputs g k) (Privacy.watch d test) := by
  have bound := (endToEndPrivacy left right sim test le).2.2
  rw [matchedShapeCount same,Nat.add_zero] at bound
  exact bound

end JobChannel.HTTPS.Agent
