import Kernel.Proofs.RunServiceRelease
import Kernel.Proofs.DmaRunDataWrites

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t u : Kernel.Proofs.Checked.Ena.Step cfg m}
  {h : Nat} {live : List RxCompletion} {P : History}

structure Stable (s t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  queue : ∀ q, s.nic.rx = some q → q.sqBase.isSome = true → t.nic.rx = some q
  pool : t.nic.ctrl.rxPool = s.nic.ctrl.rxPool
  pending : t.nic.ctrl.pendingRx = s.nic.ctrl.pendingRx
  backlog : t.nic.ctrl.rxBacklog = s.nic.ctrl.rxBacklog
  enabled : Enabled s.nic → Enabled t.nic
  mem : Frame RxRegion s.ram t.ram

def Away (a n : Nat) : Prop :=
  a + n ≤ 0x1605000 ∨ (0x1606000 ≤ a ∧ a + n ≤ 0x1610000) ∨
    (0x1620000 ≤ a ∧ a + n ≤ 2^64)

namespace Stable

theorem refl (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Stable s s :=
  ⟨fun _ eq _ => eq,rfl,rfl,rfl,id,.refl _⟩

theorem trans (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨fun q eq live => b.queue q (a.queue q eq live) live,b.pool.trans a.pool,
    b.pending.trans a.pending,b.backlog.trans a.backlog,
    fun ok => b.enabled (a.enabled ok),a.mem.trans b.mem⟩

theorem applyRing (a : Stable s t) (inv : Ring P h live s.nic s.ram) :
    frontier t.nic = frontier s.nic ∧ Ring P h live t.nic t.ram := by
  have rx := (a.queue _ inv.queue rfl).trans inv.queue.symm
  exact ⟨by rw [frontier,frontier,rx,a.pending,a.backlog],
    (inv.frame a.mem).controller rx a.pool a.pending a.backlog⟩

theorem ctrl (a : Stable s t) (v : ControllerState)
    (pool : v.rxPool = t.nic.ctrl.rxPool) (p : v.pendingRx = t.nic.ctrl.pendingRx)
    (b : v.rxBacklog = t.nic.ctrl.rxBacklog) (rss : t.nic.ctrl.rss = true → v.rss = true) :
    Stable s (withCtrl t v) :=
  ⟨a.queue,pool.trans a.pool,p.trans a.pending,b.trans a.backlog,
    fun ok => ⟨(a.enabled ok).1,rss (a.enabled ok).2⟩,a.mem⟩

theorem branch {p : Prop} [Decidable p] (a : Stable s t) (b : Stable s u) :
    Stable s (if p then t else u) := by split <;> assumption

theorem byte (a : Stable s t) {addr : Nat} (v : UInt8) (c : DmaCause) (out : Away addr 1) :
    Stable s (putByte t addr v c) := by
  dsimp only [putByte]
  split
  · refine ⟨a.queue,a.pool,a.pending,a.backlog,a.enabled,
      a.mem.trans (Frame.write t.ram _ _ ?_)⟩
    unfold Away at out
    unfold RxRegion
    rw [addr_nat (by omega)]
    omega
  · exact a

theorem scalar (a : Stable s t) {addr n : Nat} (v : Nat) (c : DmaCause)
    (out : Away addr n) : Stable s (putField t addr n v c) := by
  unfold putField
  apply List.foldlRecOn (motive := Stable s) _ _ a
  intro y prev i hi
  have lt := List.mem_range.mp hi
  apply prev.byte
  unfold Away at *
  omega

theorem reg (a : Stable s t) {off : Nat} (v : Nat) (bound : off + 4 ≤ barSize) :
    Stable s (setReg t off v) := by
  apply a.scalar
  have lo : cfg.mmioBase.toNat = 0xa8000000 := by rw [Service.bar_base]; rfl
  have hi := Service.bar_bound cfg
  exact .inr (.inr (by omega))

theorem repair (a : Stable s t) :
    Stable s ([Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail].foldl
      (fun y off => if regCurrent y off then y else setReg y off (readReg y off)) t) := by
  apply List.foldlRecOn (motive := Stable s) _ _ a
  intro y prev off mem
  apply branch prev
  apply prev.reg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide

theorem fetch (a : Stable s t) : Upon (Stable s) (txOne t) := by
  simp only [txOne]
  apply Upon.input
  intro q _
  apply Upon.input
  rintro ⟨id,frame⟩ _
  exact .some ⟨a.queue,a.pool,a.pending,a.backlog,a.enabled,a.mem⟩

theorem notify (a : Stable s t) (tail : Nat) : Stable s (ioNotify t true tail) := by
  simp only [ioNotify,Id.run,pure,↓reduceIte]
  split
  · split
    · exact a
    · split
      · exact Upon.loop (P := Stable s) (fun _ ht => ht.fetch) a _
      · exact a
  · exact a

theorem complete (a : Stable s t) (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (ready : Bool)
    (layout : DmaRun.TxTarget t.nic) : Stable s (Kernel.Proofs.Checked.Ena.completeTx t ready) := by
  have done := DmaRun.completion t ready dma layout
  have mem : Frame RxRegion t.ram (Kernel.Proofs.Checked.Ena.completeTx t ready).ram := by
    apply done.writes.frame
    intro p hit rx
    unfold RxRegion at rx
    omega
  rcases done with same | ⟨_,rest,_,eq,_,_⟩
  · rw [same]; exact a
  refine ⟨?_,?_,?_,?_,?_,a.mem.trans mem⟩
  all_goals rw [eq]
  · exact a.queue
  · exact a.pool
  · exact a.pending
  · exact a.backlog
  · exact a.enabled

theorem transmit (a : Stable s t) (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (i : Ena.Input)
    (layout : DmaRun.TxGeometry t.nic) : Stable s (serviceTx t i) := by
  change Stable s (Kernel.Proofs.Checked.Ena.completeTx (DmaRun.fetch t i) i.txReady)
  apply complete _ dma _ (layout.fetch (s := t) i).target
  dsimp only [DmaRun.fetch]
  split
  · exact a
  · split
    · exact (a.ctrl {t.nic.ctrl with txTail := none} rfl rfl rfl id).notify _
    · exact a

end Stable

end Kernel.Proofs.Direct.RunService
