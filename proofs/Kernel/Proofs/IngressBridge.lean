import Kernel.Proofs.IngressWrites
import Kernel.Proofs.RxPost
import Kernel.Proofs.RunIngressConfig

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure IoRelated (cfg : Ena.Config) {m n : Ram}
    (l : Kernel.Proofs.Checked.Ena.Step cfg m) (r : Kernel.Proofs.Checked.Ena.Step cfg n) : Prop where
  device : l.nic.nonHash = r.nic.nonHash
  mmio : l.mmioWrites = r.mmioWrites
  tx : l.txFrames = r.txFrames
  io : RxPair.IoMatch l.journal r.journal

variable {I : Invariant} {J : Strengthening} {w : InitialWorld} {e : PlatformEnv}
  {rx : Rx} {sig : SignalSchedule} {b x y : PlatformState} {k j : Nat} {t u : BusCpu}
  {g : Generation} {a : Addr} {allowed : ByteArray → Bool}

theorem Delivered.retired (h : Delivered allowed j (obsWith e sig b j) a g) :
    RetiresAt e (steppedWith e sig b j) := by
  have hit := h.2.2
  unfold obsWith obsAtRun at hit
  cases ht : transition ⟨e,sig⟩ j (stateAt ⟨e,sig⟩ b j) with
  | next c o => exact ⟨c,o,ht⟩
  | halted | failed => rw [ht] at hit; contradiction

variable [Kernel.Proofs.NetworkConfig]

theorem Delivered.provenance (h : Delivered allowed j (obsWith e sig b j) a g)
    (sources : InputRule) (hb : Booted pin w e b) (covered : CoveredPrefix e sig b j) :
    RxPair.BufferByte b.nic.cfg g.id a ∧
    Kernel.Proofs.Checked.RxBufferPostedMidStep e (steppedWith e sig b j) g.id ∧
    ∃ f, e.rxFrames (steppedWith e sig b j).stepNum = some f ∧
      (obsWith e sig b j).rxFrames = [f] ∧ allowed f = true := by
  obtain ⟨v,step,_,obs⟩ := retired_iff.mp (next_actual h.retired)
  have hit := h.2.2
  rw [obs,RxPost.journal_split] at hit
  have post := (List.mem_append.mp hit).resolve_left RxPair.io_no_payload
  have targets := (sources hb covered step).targets
  have loc := RxPost.write_posted (pos := g.pos) (id := g.id) targets post (.inl rfl)
  refine ⟨?_,(posted_iff step g.id).mpr loc.1,?_⟩
  · have cfg : (steppedWith e sig b j).nic.cfg = b.nic.cfg :=
      (congrArg NicState.cfg (raised_fields (sig j) (traceWith e sig b j)).1).trans
        (trace_cfg e sig b j)
    rw [← cfg]
    exact loc.2
  · obtain ⟨f,arr,frames⟩ := RxPost.payload_step (pos := g.pos) (id := g.id) post rfl
    obtain ⟨f',mem,ok⟩ := h.2.1
    rw [obs,frames,List.mem_singleton] at mem
    subst f'
    exact ⟨f,arr,by rw [obs,frames],ok⟩

theorem Reached.liveDelivery (h : Reached I w e sig b k x) (sources : InputRule)
    (live : Live allowed e sig b k a g) :
    CoveredPrefix e sig b (g.time+1) ∧ RxPair.BufferByte x.nic.cfg g.id a ∧
    Kernel.Proofs.Checked.RxBufferPostedMidStep e (steppedWith e sig b g.time) g.id ∧
    ∃ f, e.rxFrames (steppedWith e sig b g.time).stepNum = some f ∧
      (obsWith e sig b g.time).rxFrames = [f] ∧ allowed f = true := by
  rw [h.cfg]
  exact ⟨h.covered.mono live.past,live.delivery.provenance sources h.initial
    (h.covered.mono (Nat.le_of_lt live.past))⟩

theorem Reached.liveByte (h : Reached I w e sig b k x) (sources : InputRule)
    (live : Live allowed e sig b k a g) :
    RxPair.BufferByte x.nic.cfg g.id a := (h.liveDelivery sources live).2.1

theorem IoRelated.service {cfg : Ena.Config} {m n : Ram} {l : Kernel.Proofs.Checked.Ena.Step cfg m} {r : Kernel.Proofs.Checked.Ena.Step cfg n}
    (io : IoRelated cfg l r) (matchRx : Handling w e rx) (k : Nat) :
    let s := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg l.nic l.ram (e.rxFrames k) (e.nicInput k)
    let z := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg r.nic r.ram (rx k) (e.nicInput k)
    l.mmioWrites = r.mmioWrites ∧ l.txFrames = r.txFrames ∧
      s.rxFrames.length = z.rxFrames.length ∧
      ingressNic ⟨cfg,s.nic⟩ = ingressNic ⟨cfg,z.nic⟩ := by
  have out := RxPair.async_handling (cfg := cfg) (m := l.ram) (n := r.ram) matchRx k io.device
  exact ⟨io.mmio,io.tx,out.2.1,congrArg (fun d => (⟨cfg,d⟩ : NicState)) out.1⟩

theorem Context.deviceStep (h : Context I J w e rx sig b k x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (io : IoRelated x.nic.cfg
      (Kernel.Proofs.Checked.Ena.applyBar0Writes x.nic.cfg x.nic.dev t.external.ram (e.nicInput k))
      (Kernel.Proofs.Checked.Ena.applyBar0Writes x.nic.cfg y.nic.dev u.external.ram (e.nicInput k)))
    (cpu : ∀ a, ¬ Excluded a ∨ Kernel.Proofs.Checked.LiveAcceptedRxByte (accept w) e sig b k a →
      RxPair.CpuByte x y t.external.ram u.external.ram a) :
    let l := complete e (raiseSignal (sig k) x) t
    let r := complete (withRx e rx) (raiseSignal (sig k) y) u
    (l.2.mmioWrites = r.2.mmioWrites ∧ l.2.txFrames = r.2.txFrames ∧
      l.2.rxFrames.length = r.2.rxFrames.length ∧ ingressNic l.1.nic = ingressNic r.1.nic) ∧
    MemoryStep (accept w) e sig b k x y t.external.ram u.external.ram l.2 r.2 l.1.nic := by
  have cfg := h.right.cfg.trans h.left.cfg.symm
  have dma : x.nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [h.left.cfg]
    exact (entry h.left.initial).dma
  refine ⟨?_,RxPair.complete_memoryStep (u := u) (b := b) h.handling left
    h.pair.indexL h.pair.indexR cfg dma (h.serviceInputs left).targets io.device io.io ?_ ?_ ?_⟩
  · have xl := raised_fields (sig k) x
    have yr := raised_fields (sig k) y
    have ix := xl.2.2.1.trans h.pair.indexL
    have iy := yr.2.2.1.trans h.pair.indexR
    dsimp only [complete,withRx]
    rw [xl.1,yr.1,ix,iy]
    dsimp only [NicState.checkedAfterInstruction,NicState.checkedDeliverAsyncRx]
    rw [cfg]
    exact io.service h.handling k
  · exact fun a outside _ => cpu a (.inl outside)
  · intro a g live _ _
    exact ⟨fun _ => cpu a (.inr (live_iff.mpr ⟨g,live⟩)),h.left.liveByte h.inputs live⟩
  · intro _ wr hw pos id cause
    exact RxPost.hasId hw cause

theorem Context.effects (h : Context I J w e rx sig b k x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (io : IoRelated x.nic.cfg
      (Kernel.Proofs.Checked.Ena.applyBar0Writes x.nic.cfg x.nic.dev t.external.ram (e.nicInput k))
      (Kernel.Proofs.Checked.Ena.applyBar0Writes x.nic.cfg y.nic.dev u.external.ram (e.nicInput k)))
    (cpu : ∀ a, ¬ Excluded a ∨ Kernel.Proofs.Checked.LiveAcceptedRxByte (accept w) e sig b k a →
      RxPair.CpuByte x y t.external.ram u.external.ram a)
    (ring : t.CPL = u.CPL) (user : t.CPL = 3 → {t with external := u.external} = u)
    (reads : extractNewPortReads (raiseSignal (sig k) x).cpu.traceEventsRev.length t.traceEventsRev =
      extractNewPortReads (raiseSignal (sig k) y).cpu.traceEventsRev.length u.traceEventsRev)
    (writes : extractNewPortWrites (raiseSignal (sig k) x).cpu.traceEventsRev.length t.traceEventsRev =
      extractNewPortWrites (raiseSignal (sig k) y).cpu.traceEventsRev.length u.traceEventsRev)
    (uart : t.external.writesRev = u.external.writesRev)
    (extra : J w e rx sig b (k+1) (complete e (raiseSignal (sig k) x) t).1
      (complete (withRx e rx) (raiseSignal (sig k) y) u).1) :
    Effects J w e rx sig b k x y t u := by
  have paired := h.deviceStep (u := u) left io cpu
  exact ⟨ring,user,reads,writes,uart,paired.1,paired.2,extra⟩

end Kernel.Proofs.Direct.RunIngress
