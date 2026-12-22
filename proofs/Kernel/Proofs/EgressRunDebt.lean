import Kernel.Proofs.EgressRunTx
import Kernel.Proofs.EgressRunPostedTx
import Kernel.Proofs.Checked.Tx
import Kernel.Proofs.ServiceInit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

openEnaInternals

variable {w : InitialWorld} {s : TraceStates} {o : TraceEvents}
  {j k p id : Nat} {c : PlatformState} {f : ByteArray}

omit [Kernel.Proofs.NetworkConfig] in
theorem advance_one (p : Nat) : advance p ((p + 1) % 65536) 256 = some 1 := by
  have v : ((p + 1) % 65536 + 65536 - p % 65536) % 65536 = 1 := by omega
  simp [advance, v, Nat.mod_lt _ (by decide : 0 < 65536), guard]

theorem payload_at_publish
    (pub : Tx.publication KernelLinkMap.pinned pin w s o j p id f) :
    ∀ i : Fin f.size, peek (s j).cpu.external (Tx.bufferAddr id + BitVec.ofNat 64 i.val)
      = some f[i.val] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,call,verdict,fr,byStep,order,charges,
    _,_,_,_,_,_,_,_,bytes⟩ := pub
  have before : call ≤ j := by
    obtain ⟨h₁,h₂,h₃,_⟩ := charges
    omega
  exact (bytes j before (Nat.le_refl _)).2.2

omit [Kernel.Proofs.NetworkConfig] in
theorem PostedTx.frame {d z : Ena.Device} {m n : Ram} (h : PostedTx d m p id)
    (tx : z.tx = d.tx) (fr : Frame (⟨Tx.descriptorAtRank p,16⟩ : PhysRange).contains m n) :
    PostedTx z n p id := by
  obtain ⟨desc,read,addr⟩ := h.descriptor
  refine ⟨by rw [tx]; exact h.queue,desc,Eq.trans ?_ read,addr⟩
  apply Service.read_agree
  intro i hi
  apply fr
  dsimp only [PhysRange.contains,Tx.descriptorAtRank,enaTxSqBase,enaDmaBase]
  rw [addr_nat (by omega),addr_nat (by omega)]
  omega

structure Waiting (c : PlatformState) (p id : Nat) (f : ByteArray) : Prop where
  queue : ∃ q, c.nic.dev.tx = some q ∧ q.head = p ∧ q.sqBase = some enaTxSqBase ∧
    q.depth = 256 ∧ readTx c.nic.cfg c.nic.dev c.cpu.external q = some (id,f)
  enabled : c.nic.dev.ctrl.txSqDestroyed = false
  tail : c.nic.dev.ctrl.txTail = some ((p + 1) % 65536)
  pending : c.nic.dev.ctrl.txPending = []
  completed : c.nic.dev.ctrl.txCompleted = p
  descriptor : ∃ desc, readBytes c.cpu.external (enaTxSqBase + 16 * (p % 256)) 16 = some desc ∧
    field desc 8 6 = (Tx.bufferAddr id).toNat

omit [Kernel.Proofs.NetworkConfig] in
theorem Waiting.posted (h : Waiting c p id f) : PostedTx c.nic.dev c.cpu.external p id := by
  obtain ⟨q,tx,head,sq,depth,_⟩ := h.queue
  exact ⟨⟨q,tx,head,sq,depth⟩,h.descriptor⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Waiting.inspect (h : Waiting c p id f) :
    c.nic.dev.checkedOwedTx c.nic.cfg c.cpu.external = .unfetched ⟨p,id⟩ f := by
  obtain ⟨q,eq,head,_,depth,decoded⟩ := h.queue
  simp [Device.checkedOwedTx, h.tail, eq, head, depth, advance_one, h.pending, h.completed,
    h.enabled, decoded]

def DestroyPending (c : PlatformState) : Prop :=
  (c.nic.dev.adminHead = 11 ∧ c.nic.dev.ctrl.adminTail = some 12) ∨
  (c.nic.dev.adminHead = 12 ∧ c.nic.dev.ctrl.failed = true)

theorem Waiting.live (h : Waiting c p id f)
    (pub : Tx.publication KernelLinkMap.pinned pin w s o j p id f)
    (dma : c.nic.cfg.dma = c6iMetalLayout.nicDma) (admin : DestroyPending c) :
    Kernel.Proofs.Checked.Tx.liveSq (s j) c p := by
  obtain ⟨q,eq,head,sq,depth,_⟩ := h.queue
  have bytes := payload_at_publish pub
  obtain ⟨_,_,_,_,_,_,_,ctrl,metadata,_⟩ := pub
  exact ⟨q,id,f,eq,head,sq,h.enabled,h.tail,h.pending,admin,dma,depth,
    h.inspect,ctrl,metadata,bytes⟩

structure Timeout (w : InitialWorld) (s : TraceStates) (o : TraceEvents)
    (k j p id : Nat) (f : ByteArray) : Prop where
  publication : Tx.publication KernelLinkMap.pinned pin w s o j p id f
  teardown : ∃ r, j < r ∧ r < k ∧ Tx.destroyCommand KernelLinkMap.pinned s o r 11
  offline : Tx.nicOffline KernelLinkMap.pinned (s k)
  count : Tx.publishedCount o k = p + 1

theorem Timeout.owed (h : Timeout w s o k j p id f) (live : Waiting (s k) p id f)
    (dma : (s k).nic.cfg.dma = c6iMetalLayout.nicDma) (admin : DestroyPending (s k))
    (emitted : Tx.emittedCount o k = p) :
    Kernel.Proofs.Checked.Tx.owed KernelLinkMap.pinned s o j k p := by
  obtain ⟨_,hr,hk,_⟩ := h.teardown
  exact ⟨Nat.lt_trans hr hk,h.offline,h.count,emitted,h.teardown,
    live.live h.publication dma admin⟩

structure UserDebt (w : InitialWorld) (s : TraceStates) (o : TraceEvents)
    (k : Nat) (c : PlatformState) : Prop where
  valid : c.nic.dev.checkedOwedTx c.nic.cfg c.cpu.external ≠ .invalid
  unfetched : ∀ {p id f}, c.nic.dev.checkedOwedTx c.nic.cfg c.cpu.external = .unfetched ⟨p,id⟩ f →
    ∃ j, Kernel.Proofs.Checked.Tx.owed KernelLinkMap.pinned s o j k p ∧
      Tx.publication KernelLinkMap.pinned pin w s o j p id f
  fetched : ∀ {p id}, c.nic.dev.checkedOwedTx c.nic.cfg c.cpu.external = .fetched ⟨p,id⟩ →
    ∃ j f r, Tx.publication KernelLinkMap.pinned pin w s o j p id f ∧ j < r ∧ r < k ∧
      Tx.destroyCommand KernelLinkMap.pinned s o r 11 ∧
      Tx.nicOffline KernelLinkMap.pinned (s k) ∧
      Tx.publishedCount o k = p + 1 ∧ Tx.emittedCount o k = p + 1
  wire : ∀ {p id f}, c.nic.dev.checkedOwedTx c.nic.cfg c.cpu.external = .unfetched ⟨p,id⟩ f →
    PostedTx c.nic.dev c.cpu.external p id

theorem UserDebt.readsTx (h : UserDebt w s o k c) :
    ReadsTx c.nic.cfg c.nic.dev c.cpu.external := by
  refine ⟨h.valid,?_⟩
  intro p id f eq
  obtain ⟨_,_,pub⟩ := h.unfetched eq
  have zero : id = 0 := pub.2.2.2.2.2.1
  have len : f.size ≤ 1514 := pub.2.2.2.2.2.2.1
  exact ⟨h.wire eq,by omega,by omega⟩

theorem UserDebt.idle (tail : c.nic.dev.ctrl.txTail = none)
    (empty : c.nic.dev.ctrl.txPending = []) : UserDebt w s o k c := by
  have debt : c.nic.dev.checkedOwedTx c.nic.cfg c.cpu.external = .idle := by
    simp [Device.checkedOwedTx,tail,empty]
  constructor <;> simp [debt]

theorem Timeout.waiting (h : Timeout w s o k j p id f) (live : Waiting (s k) p id f)
    (dma : (s k).nic.cfg.dma = c6iMetalLayout.nicDma) (admin : DestroyPending (s k))
    (emitted : Tx.emittedCount o k = p) : UserDebt w s o k (s k) := by
  constructor
  · simp [live.inspect]
  · intro p' id' f' debt
    rw [live.inspect] at debt
    cases debt
    exact ⟨j,h.owed live dma admin emitted,h.publication⟩
  · simp [live.inspect]
  · intro p' id' f' debt
    rw [live.inspect] at debt
    cases debt
    exact live.posted

theorem Timeout.draining (h : Timeout w s o k j p id f)
    (tail : (s k).nic.dev.ctrl.txTail = none) (pending : (s k).nic.dev.ctrl.txPending = [id])
    (done : (s k).nic.dev.ctrl.txCompleted = p) (emitted : Tx.emittedCount o k = p + 1) :
    UserDebt w s o k (s k) := by
  have zero : id = 0 := h.publication.2.2.2.2.2.1
  have debt : (s k).nic.dev.checkedOwedTx (s k).nic.cfg (s k).cpu.external = .fetched ⟨p,id⟩ := by
    simp [Device.checkedOwedTx,tail,pending,done,zero]
  constructor
  · simp [debt]
  · simp [debt]
  · intro p' id' eq
    rw [debt] at eq
    cases eq
    obtain ⟨r,hj,hk,destroy⟩ := h.teardown
    exact ⟨j,f,r,h.publication,hj,hk,destroy,h.offline,h.count,emitted⟩
  · simp [debt]

theorem UserDebt.raised (h : UserDebt w s o k c) (signal : Option AsyncSignal) :
    UserDebt w s o k (raiseSignal signal c) := by
  have fields := raised_fields signal c
  constructor <;> rw [fields.1,fields.2.2.2.2.1]
  · exact h.valid
  · exact h.unfetched
  · exact h.fetched
  · exact h.wire

end Kernel.Proofs.Direct.EgressRun
