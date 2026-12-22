import Kernel.Proofs.NicAdminService
import Kernel.Proofs.MacLogHistory

namespace Kernel.Proofs.Direct.NicAdmin

open Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ a b : PlatformState} {o : StepObs} {i j : Nat}

def AdminEdge (e : PlatformEnv) (sig : SignalSchedule) : Check := fun k x _ obs =>
  x.nic.dev.adminHead < 3 ∧
  (obs.mmioWrites = [] ∨
    ∃ v : UInt32, obs.mmioWrites = [⟨Reg.aqDb,v⟩] ∧ v.toNat = x.nic.dev.adminHead+1) ∧
  (x.nic.dev.ctrl.adminTail = none ∨
    x.nic.dev.ctrl.adminTail = some (x.nic.dev.adminHead+1)) ∧
  Fetched e (raiseSignal (sig k) x) obs

structure History (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (k : Nat) (x : PlatformState) : Prop where
  covers : CoveredPrefix e sig b₀ k
  state : traceWith e sig b₀ k = x
  dma : x.nic.cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma
  mac : x.nic.cfg.mac = w.deviceMac
  early : Early x.nic.dev
  prior : x.nic.dev.adminHead = 2 → x.nic.dev.ctrl.failed = false →
    MacLog.Prior w (traceWith e sig b₀) k

theorem History.init (cov : CoveredPrefix e sig b₀ i) (atI : traceWith e sig b₀ i = a)
    (dma : a.nic.cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (mac : a.nic.cfg.mac = w.deviceMac)
    (reset : a.nic.dev = {resetFinished := true}) : History w e sig b₀ i a := by
  refine ⟨cov,atI,dma,mac,reset.symm ▸ after_reset,?_⟩
  rw [reset]
  intro h
  exact (show (0 : Nat) ≠ 2 by decide) h |>.elim

theorem History.edge (prev : History w e sig b₀ i a) (edge : Edge e sig i a b o)
    (check : AdminEdge e sig i a b o) : History w e sig b₀ (i+1) b := by
  have eq := (raised_fields (sig i) a).1
  obtain ⟨head,events,doorbell,wire⟩ := check
  have ready : Early (raiseSignal (sig i) a).nic.dev := eq.symm ▸ prev.early
  have p := ready.step edge (by rw [eq,prev.dma]) (by rw [eq]; exact head)
    (by rw [eq]; exact doorbell) (by rw [eq]; exact events) wire
  rw [eq] at p
  obtain ⟨cov,state,_⟩ := edge.actual prev.state prev.covers
  have cfg := edge.timing.2.2.1
  have mac : b.nic.cfg.mac = w.deviceMac := by rw [cfg,prev.mac]
  refine ⟨cov,state,by rw [cfg,prev.dma],mac,p.early,?_⟩
  intro two clean
  rcases p.head with stay | adv
  · have was := (p.stalled stay).symm.trans clean
    exact (prev.prior (stay.symm.trans two) was).mono (Nat.le_succ _)
  · have one : a.nic.dev.adminHead = 1 := by omega
    apply MacLog.Prior.next
    · rw [state]
      exact (p.reply one two clean).reported mac two clean
    · rw [prev.state,one]

theorem History.silent (prev : History w e sig b₀ i a) (edge : Edge e sig i a b o)
    (check : AdminEdge e sig i a b o) :
    a.nic.dev.tx = none ∧ a.nic.dev.rx = none ∧ b.nic.dev.tx = none ∧ b.nic.dev.rx = none ∧
    o.txFrames = [] ∧ o.rxFrames = [] ∧
    ∀ e ∈ o.mmioWrites, e.offset ≠ Reg.txSqDb ∧ e.offset ≠ Reg.rxSqDb := by
  have eq := (raised_fields (sig i) a).1
  have ready : Early (raiseSignal (sig i) a).nic.dev := eq.symm ▸ prev.early
  obtain ⟨head,events,doorbell,wire⟩ := check
  obtain ⟨post,tx,rx⟩ := ready.reaction edge (by rw [eq,prev.dma]) (by rw [eq]; exact head)
    (by rw [eq]; exact doorbell) (by rw [eq]; exact events) wire
  refine ⟨prev.early.tx,prev.early.rx,post.early.tx,post.early.rx,tx,rx,?_⟩
  intro ev mem
  rcases events with nil | ⟨v,one,_⟩
  · rw [nil] at mem
    exact (List.not_mem_nil mem).elim
  · rw [one,List.mem_singleton] at mem
    subst ev
    change Reg.aqDb ≠ Reg.txSqDb ∧ Reg.aqDb ≠ Reg.rxSqDb
    decide

end Kernel.Proofs.Direct.NicAdmin
