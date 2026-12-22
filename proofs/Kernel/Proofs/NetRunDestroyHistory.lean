import Kernel.Proofs.NetRunDestroyTrace

namespace Kernel.Proofs.Direct.NetRun.Destroy

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
  {sig : SignalSchedule} {r k : Nat} {t : BusCpu} {s : TraceStates} {o : TraceEvents}
  {c : DestroyCommand}

def NoUserReply (s : TraceStates) (o : TraceEvents) (k : Nat) : Prop :=
  ∀ j < k, (s j).cpu.CPL = 3 → Dma.otherWrites (o j).deviceJournal = []

theorem NoUserReply.first (h : Kernel.Proofs.Checked.FirstUser s k) : NoUserReply s o k :=
  fun j hj u => (h.2 j hj u).elim

theorem NoUserReply.step (h : NoUserReply s o k)
    (idle : (s k).cpu.CPL = 3 → Dma.otherWrites (o k).deviceJournal = []) :
    NoUserReply s o (k+1) := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
  · exact h j lt
  · exact idle

theorem NoUserReply.kernel (h : NoUserReply s o r)
    (priv : ∀ j, r ≤ j → j < k → (s j).cpu.CPL = 0) : NoUserReply s o k := by
  intro j hj ring
  by_cases early : j < r
  · exact h j early ring
  · rw [priv j (by omega) hj] at ring
    contradiction

def History (s : TraceStates) (o : TraceEvents) (k : Nat) : Prop :=
  ∀ tail, (s k).nic.dev.ctrl.adminTail = some tail →
    ∃ cmd, Tx.owedDestroyAt KernelLinkMap.pinned s o k cmd ∧
      (∃ j < k, Tx.destroyCommand KernelLinkMap.pinned s o j cmd.index ∧
        Unanswered cmd o j k) ∧ NoUserReply s o k

theorem History.empty (h : (s k).nic.dev.ctrl.adminTail = none) : History s o k := by
  intro tail eq
  rw [h] at eq
  contradiction

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem Outstanding.history (h : Outstanding c s o r k)
    (dma : (s k).nic.cfg.dma = c6iMetalLayout.nicDma)
    (down : ramReadU32 (s k).cpu.external 0x62a9d8 = 0)
    (pending : Pending c (s k).nic.dev) (prior : NoUserReply s o k) :
    History s o k :=
  fun _ _ => ⟨c,h.atStep dma down pending,⟨r,h.before,h.issued,h.clear⟩,prior⟩

theorem published (boot : Booted pin w e b) (step : BusStep e (steppedWith e sig b r) t)
    (armed : barEvents (traceWith e sig b r).nic.cfg (traceWith e sig b r).cpu.external = [])
    (ip : (traceWith e sig b r).cpu.RIP = 0x209e14)
    (priv : (traceWith e sig b r).cpu.CPL = 0)
    (down : ramReadU32 (traceWith e sig b r).cpu.external 0x62a9d8 = 0)
    (sq : c = .cq → (traceWith e sig b r).nic.dev.ctrl.txSqDestroyed = true)
    (data : Bytes c (traceWith e sig b r).cpu.external)
    (write : t.external.ram = NicBar.store (traceWith e sig b r).cpu.external
      Reg.aqDb (BitVec.ofNat 32 (c.index + 1)))
    (prior : NoUserReply (traceWith e sig b) (obsWith e sig b) r)
    (post : ∀ tail, (traceWith e sig b (r+1)).nic.dev.ctrl.adminTail = some tail →
      Pending c (traceWith e sig b (r+1)).nic.dev ∧
      ramReadU32 (traceWith e sig b (r+1)).cpu.external 0x62a9d8 = 0 ∧
      ∀ x ∈ (obsWith e sig b r).deviceJournal, ¬ Dma.within x (enaAcqBase + 64 * c.index) 64)
    (targets : let a := steppedWith e sig b r
               DmaRun.ServiceTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)) :
    Tx.destroyCommand KernelLinkMap.pinned (traceWith e sig b) (obsWith e sig b) r c.index ∧
    History (traceWith e sig b) (obsWith e sig b) (r+1) := by
  obtain ⟨command,keep⟩ := submitted boot step armed ip priv down sq data write targets
  refine ⟨command,?_⟩
  intro tail eq
  obtain ⟨pending,offline,clear⟩ := post tail eq
  have h := Outstanding.begin command keep clear
  have dma : (traceWith e sig b (r+1)).nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [RunIngress.trace_cfg]
    exact (Direct.entry boot).dma
  apply h.history dma offline pending _ tail eq
  apply prior.step
  rw [priv]
  intro bad
  contradiction

end Kernel.Proofs.Direct.NetRun.Destroy
