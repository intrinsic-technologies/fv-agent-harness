import Kernel.Proofs.DmaRunRxReady
import Kernel.Proofs.RunServiceControl
import Kernel.Proofs.RunServiceAsync

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d x : Ena.Device}
  {q : IoQueue} {c : RxCompletion} {pos id : Nat}

theorem descriptor_id {data : Array UInt8} (hid : id < 32) (len : data.size = 16)
    (lo : data[4]? = some id.toUInt8) (hi : data[5]? = some 0) :
    field ⟨data⟩ 4 2 = id := by
  have h4 : 4 < data.size := by omega
  have h5 : 5 < data.size := by omega
  rw [Array.getElem?_eq_getElem h4] at lo
  rw [Array.getElem?_eq_getElem h5] at hi
  change (ByteArray.mk data)[4]!.toNat + 256 * ((ByteArray.mk data)[5]!.toNat + 256 * 0) = id
  rw [getElem!_pos (ByteArray.mk data) 4 h4,getElem!_pos (ByteArray.mk data) 5 h5]
  change data[4].toNat + 256 * (data[5].toNat + 256 * 0) = id
  rw [Option.some.inj lo,Option.some.inj hi]
  change id % 256 + 256 * (0 + 256 * 0) = id
  omega

def Clear (x : Ena.Device) (c : RxCompletion) : Prop :=
  (!x.ctrl.rxPool.any (fun p => p.1 == c.position || field ⟨p.2⟩ 4 2 == c.id)) = true

theorem Clear.apart (h : Clear x c) (hid : id < 32)
    {data : Array UInt8} (mem : (pos,data) ∈ x.ctrl.rxPool) (len : data.size = 16)
    (lo : data[4]? = some id.toUInt8) (hi : data[5]? = some 0) :
    c.position ≠ pos ∧ c.id ≠ id := by
  have miss : ¬ (pos = c.position ∨ id = c.id) := by
    intro hit
    have bad : x.ctrl.rxPool.any
        (fun p => p.1 == c.position || field ⟨p.2⟩ 4 2 == c.id) = true := by
      apply List.any_eq_true.mpr
      refine ⟨_,mem,?_⟩
      simpa only [Bool.or_eq_true,beq_iff_eq,descriptor_id hid len lo hi] using hit
    unfold Clear at h
    rw [bad] at h
    contradiction
  exact ⟨fun e => miss (.inl e.symm),fun e => miss (.inr e.symm)⟩

structure Progress (d x : Ena.Device) : Prop where
  posted : ∀ pos id, Dma.posted x pos id → Dma.posted d pos id
  queue : ∀ q, x.rx = some q → 0 < q.posted →
    ∃ start, d.rx = some start ∧ start.head ≤ q.head ∧ start.posted = q.posted ∧
      start.cqBase = q.cqBase ∧ start.depth = q.depth
  subset : x.ctrl.rxPool ⊆ d.ctrl.rxPool

theorem Unposted.progress (h : Unposted d x) : Progress d x := by
  constructor
  · rintro pos id ⟨hid,⟨q,hq,lt⟩,⟨data,mem,desc⟩,apart⟩
    obtain ⟨q₀,orig,_,n,_⟩ := h.queue _ hq (by omega)
    rcases h.sources with ⟨pool,pending⟩ | ⟨pool,_⟩
    case inr => rw [pool] at mem; contradiction
    rw [pool] at mem
    refine ⟨hid,⟨q₀,orig,n.symm ▸ lt⟩,⟨data,mem,desc⟩,?_⟩
    intro c hc
    change c ∈ waiting d at hc
    rw [← pending] at hc
    exact apart c hc
  · intro q hq pos
    obtain ⟨q₀,orig,e,rest⟩ := h.queue _ hq pos
    exact ⟨q₀,orig,Nat.le_of_eq e,rest⟩
  · rcases h.sources with ⟨pool,_⟩ | ⟨pool,_⟩ <;> simp [pool]

theorem Progress.publish (h : Progress d x) (hq : x.rx = some q)
    (hc : x.ctrl.pendingRx = some c) (clear : Clear x c) :
    Progress d (RunService.publish x q) := by
  constructor
  · rintro pos id ⟨hid,⟨q',eq,lt⟩,⟨data,mem,len,lo,hi⟩,apart⟩
    have same : {q with head := q.head + 1} = q' := Option.some.inj eq
    subst q'
    apply h.posted
    refine ⟨hid,⟨q,hq,lt⟩,⟨data,mem,len,lo,hi⟩,?_⟩
    intro a ha
    rw [hc,Option.toList_some,List.cons_append,List.nil_append] at ha
    rcases List.mem_cons.mp ha with rfl | old
    · exact clear.apart hid mem len lo hi
    · apply apart
      change a ∈ waiting (RunService.publish x q)
      rw [waiting_publish]
      exact old
  · intro q' eq pos
    have same : {q with head := q.head + 1} = q' := Option.some.inj eq
    subst q'
    obtain ⟨q₀,orig,le,rest⟩ := h.queue q hq pos
    exact ⟨q₀,orig,Nat.le_succ_of_le le,rest⟩
  · exact h.subset

def Advances (rx : Option IoQueue) (y : Ena.Device) : Prop :=
  ∀ q, rx = some q → ∃ n, q.head ≤ n ∧ y.rx = some {q with head := n}

def Valid (d : Ena.Device) (rx : Option IoQueue) (w : DmaWrite) : Prop :=
  ∀ y, Advances rx y → Dma.receiveWrite d y w

theorem NonRx.ok {w : DmaWrite} (h : NonRx w.cause) {rx : Option IoQueue} :
    Valid d rx w := fun y _ => h.valid _ y

structure Deferred (d : Ena.Device) (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  progress : Progress d s.nic
  log : ∀ w ∈ s.journalRev, Valid d s.nic.rx w

theorem Before.deferred (h : Before d s) : Deferred d s :=
  ⟨(Stores.dev h).progress,fun w hw => NonRx.ok (Stores.log (s := s) h w hw)⟩

theorem Unposted.waiting_of_pending (h : Unposted d x) (hc : x.ctrl.pendingRx = some c) :
    c ∈ waiting d := by
  have mem : c ∈ waiting x := by simp [waiting,hc]
  rcases h.sources with ⟨_,eq⟩ | ⟨_,eq⟩
  · rw [← eq]; exact mem
  · rw [eq] at mem
    contradiction

theorem Unposted.entry (h : Unposted d x) (hq : x.rx = some q)
    (hc : x.ctrl.pendingRx = some c) (prod : c.producer = q.head) (id : c.id < 32)
    (bound : q.head < q.posted) {off : Nat} (lt : off < 16) (b : UInt8) :
    Valid d (some {q with head := q.head + 1})
      ⟨.rxCq c.position c.id q.head,BitVec.ofNat 64 (0x1605000 + q.head % 256 * 16 + off),b⟩ := by
  intro y adv
  obtain ⟨q₀,h₀,head,post,_⟩ := h.queue q hq (by omega)
  obtain ⟨n,le,r⟩ := adv _ rfl
  refine ⟨id,?_,⟨q₀,_,h₀,r,Nat.le_of_eq head,le,by rw [post]; exact bound⟩,
    .inr ⟨c,?_,rfl,rfl,prod⟩⟩
  · dsimp only [Dma.within]
    rw [addr_nat (by omega),show enaRxCqBase = 0x1605000 from rfl]
    omega
  · exact h.waiting_of_pending hc

theorem Before.publish (h : Before d s) (_dma : cfg.dma = c6iMetalLayout.nicDma)
    (hq : s.nic.rx = some q) (hc : s.nic.ctrl.pendingRx = some c)
    (live : liveRx cfg s.nic q = true) (prod : c.producer = q.head) (hid : c.id < 32)
    (clear : Clear s.nic c) (ready : DmaRun.RxReady d) :
    Deferred d (writeRxCq (withCtrl s (popped s.nic.ctrl)) q c) := by
  have bound : q.head < q.posted := by
    unfold liveRx at live
    split at live
    · contradiction
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at live
      exact live.1.1.1.2
  obtain ⟨start,h₀,_,_,cq,sz⟩ := (Stores.dev h).queue q hq (by omega)
  obtain ⟨oldBase,oldDepth⟩ := ready.queue start h₀
  have base : q.cqBase = 0x1605000 := cq.symm.trans oldBase
  have depth : q.depth = 256 := sz.symm.trans oldDepth
  let R := Valid d (some {q with head := q.head + 1})
  have old : Stores (fun _ => True) R (withCtrl s (popped s.nic.ctrl)) :=
    ⟨trivial,fun w hw => NonRx.ok (Stores.log (s := s) h w hw)⟩
  constructor
  · rw [cq_nic]
    exact h.deferred.progress.publish hq hc clear
  · rw [cq_nic]
    suffices step : Stores (fun _ => True) R (writeRxCq (withCtrl s (popped s.nic.ctrl)) q c)
      from step.log
    dsimp only [writeRxCq,ringEntry]
    suffices done : ∀ t : Kernel.Proofs.Checked.Ena.Step cfg m, Stores (fun _ => True) R t →
        Stores (fun _ => True) R (withQueue t false {q with head := q.head + 1}) by
      apply done
      rw [base,depth]
      iterate 7 apply Stores.scalar
      · exact old
      all_goals
        intro j hj b
        try rw [Nat.add_assoc (0x1605000 + q.head % 256 * 16)]
        exact (Stores.dev h).entry hq hc prod hid bound (by omega) b
    exact fun _ ht => ⟨trivial,ht.log⟩

theorem Before.finish (h : Before d s) (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input)
    (ready : DmaRun.RxReady d) :
    Deferred d (finishRx s i) := by
  simp only [finishRx]
  split
  · rename_i c q hc hq
    split
    · rename_i go
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at go
      have small := ready.ids c ((Stores.dev h).waiting_of_pending hc)
      exact h.publish dma hq hc go.1.1.1.1.2 go.1.1.1.2 small go.2 ready
    · exact h.deferred
  · exact h.deferred

end Kernel.Proofs.Direct.RunService
