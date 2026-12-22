import Kernel.Proofs.RunIngressMemory
import Kernel.Proofs.RunIngressInputs
import Kernel.Proofs.RunConclusions
import Kernel.Spec.Guarantees.Arrivals

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev Rx := Nat → Option ByteArray
abbrev accept (w : InitialWorld) := allowedIngressFrame (effectiveCfg pin w.deviceMac)
abbrev withRx (e : PlatformEnv) (rx : Rx) := { e with rxFrames := rx }
abbrev Handling (w : InitialWorld) (e : PlatformEnv) (rx : Rx) :=
  SameRxHandling (accept w) e.nicInput e.rxFrames rx

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
variable {b x y : PlatformState} {k : Nat} {I : Invariant} {t u : BusCpu}

theorem boot (hb : Booted pin w e b) (rx : Rx) : Booted pin w (withRx e rx) b := by
  refine ⟨hb.1,hb.2.1,?_⟩
  have eq := hb.2.2
  rw [boot_unfold,entry_decompose] at eq ⊢
  exact eq

abbrev Strengthening := InitialWorld → PlatformEnv → Rx → SignalSchedule → PlatformState → Relation

variable {J : Strengthening}

structure Pair (J : Strengthening) (w : InitialWorld) (e : PlatformEnv)
    (rx : Rx) (sig : SignalSchedule) (b : PlatformState) (k : Nat)
    (x y : PlatformState) : Prop where
  extra : J w e rx sig b k x y
  indexL : x.stepNum = k
  indexR : y.stepNum = k
  clockL : x.tsc = e.clock.sample k
  clockR : y.tsc = e.clock.sample k
  cursor : x.rxCursor = y.rxCursor
  nic : ingressNic x.nic = ingressNic y.nic
  ring : x.cpu.CPL = y.cpu.CPL
  user : x.cpu.CPL = 3 → {x.cpu with external := y.cpu.external} = y.cpu
  ram : Memory (accept w) e sig b k x y

theorem Pair.init (hb : Booted pin w e b) (extra : J w e rx sig b 0 b b) :
    Pair J w e rx sig b 0 b b :=
  let en := entry hb
  ⟨extra,en.step,en.step,en.ticks,en.ticks,rfl,rfl,rfl,fun _ => rfl,.init⟩

structure Reached (I : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop where
  initial : Booted pin w e b
  covered : CoveredPrefix e sig b k
  actual : traceWith e sig b k = x
  inv : I w e sig b k x
  intact : Intact w b x
  cfg : x.nic.cfg = b.nic.cfg

theorem reached (run : InductiveRun I) (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k) :
    Reached I w e sig b k (traceWith e sig b k) :=
  let h := run.atBoundary hb cov
  ⟨hb,cov,rfl,h.1,h.2.1,h.2.2⟩

structure Context (I : Invariant) (J : Strengthening) (w : InitialWorld) (e : PlatformEnv)
    (rx : Rx) (sig : SignalSchedule) (b : PlatformState) (k : Nat) (x y : PlatformState) : Prop where
  handling : Handling w e rx
  left : Reached I w e sig b k x
  right : Reached I w (withRx e rx) sig b k y
  pair : Pair J w e rx sig b k x y
  inputs : InputRule

theorem Context.serviceInputs (h : Context I J w e rx sig b k x y)
    (left : BusStep e (raiseSignal (sig k) x) t) :
    ServiceInputs x.nic.cfg x.nic.dev t.external.ram (e.nicInput k) := by
  have step : BusStep e (steppedWith e sig b k) t := by
    change BusStep e (raiseSignal (sig k) (traceWith e sig b k)) t
    rwa [h.left.actual]
  have inputs := h.inputs h.left.initial h.left.covered step
  let z := raiseSignal (sig k) (traceWith e sig b k)
  change ServiceInputs z.nic.cfg z.nic.dev t.external.ram (e.nicInput z.stepNum) at inputs
  have fields := raised_fields (sig k) x
  unfold z at inputs
  rwa [h.left.actual,fields.1,fields.2.2.1,h.pair.indexL] at inputs

structure Effects (J : Strengthening) (w : InitialWorld) (e : PlatformEnv)
    (rx : Rx) (sig : SignalSchedule) (b : PlatformState) (k : Nat)
    (x y : PlatformState) (t u : BusCpu) : Prop where
  ring : t.CPL = u.CPL
  user : t.CPL = 3 → {t with external := u.external} = u
  reads : extractNewPortReads (raiseSignal (sig k) x).cpu.traceEventsRev.length t.traceEventsRev =
    extractNewPortReads (raiseSignal (sig k) y).cpu.traceEventsRev.length u.traceEventsRev
  writes : extractNewPortWrites (raiseSignal (sig k) x).cpu.traceEventsRev.length t.traceEventsRev =
    extractNewPortWrites (raiseSignal (sig k) y).cpu.traceEventsRev.length u.traceEventsRev
  uart : t.external.writesRev = u.external.writesRev
  service :
    let l := complete e (raiseSignal (sig k) x) t
    let r := complete (withRx e rx) (raiseSignal (sig k) y) u
    l.2.mmioWrites = r.2.mmioWrites ∧ l.2.txFrames = r.2.txFrames ∧
      l.2.rxFrames.length = r.2.rxFrames.length ∧ ingressNic l.1.nic = ingressNic r.1.nic
  bytes :
    let l := complete e (raiseSignal (sig k) x) t
    let r := complete (withRx e rx) (raiseSignal (sig k) y) u
    MemoryStep (accept w) e sig b k x y t.external.ram u.external.ram l.2 r.2 l.1.nic
  extra : J w e rx sig b (k+1) (complete e (raiseSignal (sig k) x) t).1
    (complete (withRx e rx) (raiseSignal (sig k) y) u).1

theorem Effects.outputs (h : Effects J w e rx sig b k x y t u) :
    SameOutputs (complete e (raiseSignal (sig k) x) t).2
      (complete (withRx e rx) (raiseSignal (sig k) y) u).2 :=
  ⟨h.reads,h.writes,h.service.1,h.service.2.1,congrArg List.reverse h.uart⟩

theorem Effects.advance (h : Effects J w e rx sig b k x y t u)
    (ctx : Context I J w e rx sig b k x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Pair J w e rx sig b (k+1) (complete e (raiseSignal (sig k) x) t).1
      (complete (withRx e rx) (raiseSignal (sig k) y) u).1 := by
  have el : Edge e sig k x _ _ := left.retire
  have er : Edge (withRx e rx) sig k y _ _ := right.retire
  obtain ⟨il,cl⟩ := el.clock ctx.pair.indexL ctx.pair.clockL
  obtain ⟨ir,cr⟩ := er.clock ctx.pair.indexR ctx.pair.clockR
  refine ⟨h.extra,il,ir,cl,cr,?_,h.service.2.2.2,h.ring,?_,
    ctx.pair.ram.step ctx.left.covered ctx.left.actual el
      (replay_complete left) (replay_complete right) h.bytes⟩
  · rw [el.timing.2.2.2,er.timing.2.2.2,ctx.pair.cursor,h.service.2.2.1]
  · intro h3
    let ram := (complete (withRx e rx) (raiseSignal (sig k) y) u).1.cpu.external
    have regs := congrArg (fun z : BusCpu => ({z with external := ram} : X86.State Ram)) (h.user h3)
    exact regs

structure Local (I : Invariant) (J : Strengthening) : Prop where
  init : ∀ {w e rx b}, Booted pin w e b → Handling w e rx → ∀ sig, J w e rx sig b 0 b b
  user : ∀ {w e rx sig b k x y}, Context I J w e rx sig b k x y → x.cpu.CPL = 3 →
    (retiredMemory e (raiseSignal (sig k) x)).isSome =
      (retiredMemory (withRx e rx) (raiseSignal (sig k) y)).isSome
  retire : ∀ {w e rx sig b k x y t u}, Context I J w e rx sig b k x y →
    BusStep e (raiseSignal (sig k) x) t → Preserved w x t →
    BusStep (withRx e rx) (raiseSignal (sig k) y) u → Preserved w y u →
    Effects J w e rx sig b k x y t u
  inputs : InputRule

theorem Reached.attempt (h : Reached I w e sig b k x) (run : InductiveRun I) :
    UserGap e (raiseSignal (sig k) x) ∨
    ∃ t, BusStep e (raiseSignal (sig k) x) t ∧ Preserved w x t := by
  rcases run.step h.initial h.covered h.actual h.inv h.intact with gap | ⟨t,ht,hp,_⟩
  · exact .inl gap
  · exact .inr ⟨t,ht,hp⟩

theorem Local.gap (law : Local I J) (run : InductiveRun I)
    (ctx : Context I J w e rx sig b k x y) :
    UserGap e (raiseSignal (sig k) x) ↔ UserGap (withRx e rx) (raiseSignal (sig k) y) := by
  constructor
  · intro gap
    rcases ctx.right.attempt run with g | ⟨u,hu,_⟩
    · exact g
    · have ring := ((raised_fields (sig k) x).2.2.2.2.2.2.1).symm.trans
        ((userGap_iff_raw _ _).mp gap).1
      have eq := law.user ctx ring
      rw [(gap_fails gap).1,hu.ram] at eq
      exact Bool.noConfusion eq
  · intro gap
    rcases ctx.left.attempt run with g | ⟨t,ht,_⟩
    · exact g
    · have ring := ((raised_fields (sig k) y).2.2.2.2.2.2.1).symm.trans
        ((userGap_iff_raw _ _).mp gap).1
      have eq := law.user ctx (ctx.pair.ring.trans ring)
      rw [ht.ram,(gap_fails gap).1] at eq
      exact Bool.noConfusion eq

theorem simulation (run : InductiveRun I) (law : Local I J) (hb : Booted pin w e b)
    (handling : Handling w e rx) (sig : SignalSchedule) :
    Simulation e b (withRx e rx) b sig (Pair J w e rx sig b) (fun _ => SameOutputs) := by
  have hb' := boot hb rx
  refine ⟨.init hb (law.init hb handling sig),?_,?_⟩
  · intro k hl hr pair
    exact law.gap run ⟨handling,reached run hb hl,reached run hb' hr,pair,law.inputs⟩
  · intro k hl hr pair z o step
    have ctx : Context I J w e rx sig b k (traceWith e sig b k)
        (traceWith (withRx e rx) sig b k) :=
      ⟨handling,reached run hb hl,reached run hb' hr,pair,law.inputs⟩
    have ok : ¬ UserGap e (steppedWith e sig b k) :=
      fun gap => gap.not_retires ⟨_,_,step⟩
    obtain ⟨t,ht,pt⟩ := (ctx.left.attempt run).resolve_left ok
    obtain ⟨u,hu,pu⟩ := (ctx.right.attempt run).resolve_left
      (fun gap => ok ((law.gap run ctx).mpr gap))
    obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (step.symm.trans ht.retire)
    have effects := law.retire ctx ht pt hu pu
    exact ⟨_,_,hu.retire,effects.outputs,effects.advance ctx ht hu⟩

end Kernel.Proofs.Direct.RunIngress
