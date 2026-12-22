import Kernel.Proofs.Checked.Egress
import Kernel.Proofs.Checked.Memory
import Kernel.Proofs.Checked.Transport
import Kernel.Proofs.Footprint
import Kernel.Proofs.Security

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {o : StepObs}
variable {sig : SignalSchedule} {k : Nat} {t : BusCpu}

structure InductiveRun (I : Invariant) : Prop where
  init : ∀ {w e b}, Booted pin w e b → ∀ sig, I w e sig b 0 b
  step : ∀ {w e sig b k c}, Booted pin w e b → CoveredPrefix e sig b k →
    traceWith e sig b k = c → I w e sig b k c → Intact w b c →
    UserGap e (raiseSignal (sig k) c) ∨
    ∃ t, BusStep e (raiseSignal (sig k) c) t ∧ Preserved w c t ∧
      (c.cpu.CPL = 0 →
        BitVec.extractLsb' 0 2 (raiseSignal (sig k) c).cpu.CS.selector = 0#2 ∧
        (t.CPL = 0 ∨ t.CPL = 3)) ∧
      I w e sig b (k+1) (complete e (raiseSignal (sig k) c) t).1
variable {I : Invariant}

theorem InductiveRun.atBoundary (r : InductiveRun I)
    (hb : Booted pin w e b) (hc : CoveredPrefix e sig b k) :
    let c := traceWith e sig b k
    I w e sig b k c ∧ Intact w b c ∧ c.nic.cfg = b.nic.cfg := by
  induction k with
  | zero => exact ⟨r.init hb sig,initial_intact hb,rfl⟩
  | succ k ih =>
    have prev := hc.mono (Nat.le_succ k)
    obtain ⟨inv,h,cfg⟩ := ih prev
    rcases r.step hb prev rfl inv h with gap | ⟨t,ht,hp,_,inv'⟩
    · exact False.elim (hc k (Nat.lt_succ_self _) gap)
    · have advance := next_trace (b₀ := b) (e := e) (sig := sig) (k := k) ht.retire
      have edge : Edge e sig k (traceWith e sig b k) _ _ := ht.retire
      have en := entry hb
      rw [advance.1]
      exact ⟨inv',h.step hb.1 (cfg.symm ▸ en.dma) (cfg.symm ▸ en.bar) ht hp,
        edge.timing.2.2.1.trans cfg⟩

theorem InductiveRun.safe (r : InductiveRun I) : Kernel.Proofs.Checked.InterruptSafety pin := by
  intro w e hw he
  obtain ⟨b,boot,_⟩ := boot_exists (w := w) hw e
  have hb : Booted pin w e b := ⟨hw,he,boot⟩
  refine ⟨b,boot,fun sig => ⟨?_,?_⟩⟩
  · intro k hc
    obtain ⟨inv,h,_⟩ := r.atBoundary hb hc
    rcases r.step hb hc rfl inv h with gap | ⟨t,ht,_⟩
    · exact .inr gap
    · exact .inl ⟨_,_,ht.retire⟩
  · intro k hc h0
    obtain ⟨inv,h,_⟩ := r.atBoundary hb hc
    rcases r.step hb hc rfl inv h with gap | ⟨t,ht,_,hs,_⟩
    · have h3 := gap_at_user (b := b) (env := e) (sig := sig) (k := k) gap
      rw [h0] at h3
      contradiction
    · exact ht.safe (hs h0).1 (hs h0).2

theorem InductiveRun.image (r : InductiveRun I) : Kernel.Proofs.Checked.KernelImageIntegrity pin := by
  intro w e sig b hb k hc
  have h := (r.atBoundary hb hc).2.1
  exact ⟨((boot_immutable hb).frame (h.frame.mono (fun _ hp => .inl hp))).spec,
    fun h0 => (executable_iff _).mpr (h.text h0)⟩

theorem InductiveRun.mask (r : InductiveRun I) : Kernel.Proofs.Checked.InterruptMasking pin :=
  fun _ _ _ _ hb _ hc => (r.atBoundary hb hc).2.1.masked

theorem InductiveRun.payload (r : InductiveRun I) : Kernel.Proofs.Checked.ProtectedFileIntegrity pin := by
  intro w e sig b hb id hp k pa hc ha
  have := (protected_iff hb.1).mp hp
  subst id
  exact (r.atBoundary hb hc).2.1.frame pa (.inr (.inl ha))

theorem InductiveRun.footprint (r : InductiveRun I) : Kernel.Proofs.Checked.MemoryFootprint pin := by
  intro w e sig b hb k p hc hp
  apply Classical.byContradiction
  intro hn
  have frame := (r.atBoundary hb hc).2.1.frame p (.inr (.inr hn))
  exact hn (boot_footprint hb p (by change (peek b.cpu.external p).isSome = true; rw [← frame]; exact hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem Tx_allowed {a : KernelArtifact} {s : TraceStates} {obs : TraceEvents}
    {covered : Nat → Prop} {lm : KernelLinkMap}
    (h : Kernel.Proofs.Checked.Tx.authority lm a w s obs k covered) :
    EmittedFramesAllowed (effectiveCfg a w.deviceMac) (obs k) := by
  intro f hf
  obtain ⟨j,p,id,g,_,pub,_,eq,_⟩ := h.2 (List.ne_nil_of_mem hf)
  rw [eq,List.mem_singleton] at hf
  subst f
  exact pub.2.2.2.2.2.2.2.2.2.2.1

theorem ring3_quiet (h : Kernel.Proofs.Checked.selectedNetworkTransportIsolation) (hb : Booted pin w e b)
    (hc : CoveredPrefix e sig b (k+1)) (user : (traceWith e sig b k).cpu.CPL = 3) :
    CpuNicQuiet (obsWith e sig b k) := by
  have step := ((h sig).2 w e b hb).2.2 k (hc.mono (Nat.le_succ k))
  exact ((step.2.2.2.2.2.2.2 hc).2.2.2.2.2.1 user).2.2.1
end Kernel.Proofs.Direct
