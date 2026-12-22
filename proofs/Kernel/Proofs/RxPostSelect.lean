import Kernel.Proofs.ServiceOpen
import Kernel.Spec.Guarantees.Dma

namespace Kernel.Proofs.Direct.RxPost
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

openEnaInternals

variable {cfg : Ena.Config} {d x : Ena.Device} {q : IoQueue} {rank : Nat}

def Wire (pos id : Nat) (desc : ByteArray) : Prop :=
  id < 32 ∧ desc.size = 16 ∧ field desc 3 1 = 0x3c + phase pos 256 ∧
    field desc 0 2 = 2048 ∧ field desc 4 2 = id ∧ field desc 8 6 = enaRxBufBase + id * 2048

def Wires (pool : List (Nat × Array UInt8)) : Prop :=
  ∀ ⦃pos data⦄, (pos, data) ∈ pool → Wire pos (field ⟨data⟩ 4 2) ⟨data⟩

theorem Wires.subset {xs ys : List (Nat × Array UInt8)} (h : Wires xs) (sub : ys ⊆ xs) :
    Wires ys := fun _ _ mem => h (sub mem)

theorem Wires.eraseIdx {xs : List (Nat × Array UInt8)} (h : Wires xs) (i : Nat) :
    Wires (xs.eraseIdx i) := h.subset List.eraseIdx_subset

theorem Wires.append {xs ys : List (Nat × Array UInt8)} (h : Wires xs) (k : Wires ys) :
    Wires (xs ++ ys) := by
  intro pos data mem
  exact (List.mem_append.mp mem).elim (fun hx => h hx) (fun hy => k hy)

theorem Wire.singleton {pos id : Nat} {desc : ByteArray} (w : Wire pos id desc) :
    Wires [(pos,desc.data)] := by
  intro j data mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
  change Wire _ (field desc 4 2) desc
  rw [w.2.2.2.2.1]
  exact w

structure Targets (cfg : Ena.Config) (d : Ena.Device) : Prop where
  wires : Wires d.ctrl.rxPool
  queue : d.ctrl.rxPool ≠ [] → ∀ q, d.rx = some q →
    cfg.dmaBase = enaDmaBase ∧ q.cqBase = enaRxCqBase ∧ q.depth = 256

theorem Targets.empty (nil : d.ctrl.rxPool = []) : Targets cfg d := by
  refine ⟨?_,fun ne => (ne nil).elim⟩
  rw [nil]
  intro _ _ mem
  contradiction

structure Published (d : Ena.Device) (pos id : Nat) : Prop where
  hasId : d.rxPoolHasId id = true
  posted : Dma.posted d pos id

structure Pool (d x : Ena.Device) : Prop where
  subset : x.ctrl.rxPool ⊆ d.ctrl.rxPool
  pending : (d.ctrl.pendingRx.toList ++ d.ctrl.rxBacklog) ⊆
    (x.ctrl.pendingRx.toList ++ x.ctrl.rxBacklog)
  queue : ∀ q, x.rx = some q → ∃ q₀, d.rx = some q₀ ∧ q₀.posted = q.posted ∧ q₀.head ≤ q.head ∧
    q₀.cqBase = q.cqBase ∧ q₀.depth = q.depth

theorem Pool.refl (d : Ena.Device) : Pool d d :=
  ⟨fun _ h => h,fun _ h => h,fun q h => ⟨q,h,rfl,Nat.le_refl _,rfl,rfl⟩⟩

structure Programmed (d : Ena.Device) : Prop where
  wires : Wires d.ctrl.rxPool
  queue : ∀ q, d.rx = some q → q.cqBase = enaRxCqBase ∧ q.depth = 256

theorem Programmed.empty (nil : d.ctrl.rxPool = []) (absent : d.rx = none) : Programmed d := by
  refine ⟨?_,?_⟩
  · rw [nil]
    intro _ _ mem
    contradiction
  · simp [absent]

theorem Programmed.targets (h : Programmed d) (dma : cfg.dma = c6iMetalLayout.nicDma) :
    Targets cfg d := by
  refine ⟨h.wires,fun _ q hq => ⟨?_,h.queue q hq⟩⟩
  rw [Ena.Config.dmaBase,dma]
  rfl

theorem Programmed.keep (h : Programmed d) (pool : x.ctrl.rxPool = d.ctrl.rxPool)
    (rx : x.rx = d.rx) : Programmed x := by
  constructor
  · rw [pool]; exact h.wires
  · rw [rx]; exact h.queue

theorem Programmed.ofPool (h : Programmed d) (pool : Pool d x) : Programmed x := by
  refine ⟨h.wires.subset pool.subset,?_⟩
  intro q eq
  obtain ⟨q₀,old,_,_,base,depth⟩ := pool.queue q eq
  rw [← base,← depth]
  exact h.queue q₀ old

theorem selected {α β : Type} {o : Option α} {k : α → Option β} {b : β}
    (h : (o >>= k) = some b) : ∃ a, o = some a ∧ k a = some b := by
  cases o with
  | none => contradiction
  | some a => exact ⟨a,rfl,h⟩

theorem passed {β : Type} {p : Prop} [Decidable p] {k : Unit → Option β} {b : β}
    (h : ((guard p : Option Unit) >>= k) = some b) : p ∧ k () = some b := by
  by_cases hp : p
  · exact ⟨hp,by simpa [guard,hp] using h⟩
  · simp [guard,hp] at h
    cases h

private theorem bytes_of_id {data : Array UInt8} {id : Nat}
    (size : data.size = 16) (hid : id < 32) (eq : field ⟨data⟩ 4 2 = id) :
    data[4]? = some id.toUInt8 ∧ data[5]? = some 0 := by
  have h4 : 4 < data.size := by omega
  have h5 : 5 < data.size := by omega
  have eq' : data[4].toNat + 256 * (data[5].toNat + 256 * 0) = id := by
    change (ByteArray.mk data)[4]!.toNat + 256 * ((ByteArray.mk data)[5]!.toNat + 256 * 0) = id at eq
    rw [getElem!_pos (ByteArray.mk data) 4 h4,
        getElem!_pos (ByteArray.mk data) 5 h5] at eq
    exact eq
  rw [Array.getElem?_eq_getElem h4,Array.getElem?_eq_getElem h5]
  constructor
  · congr 1
    apply UInt8.toNat_inj.mp
    change data[4].toNat = id % 256
    omega
  · congr 1
    apply UInt8.toNat_inj.mp
    change data[5].toNat = 0
    omega

private theorem noclash {pos id : Nat} {cs : List RxCompletion}
    (h : (!cs.any fun c => c.id == id || c.position == pos) = true) (c : RxCompletion)
    (hc : c ∈ cs) : c.position ≠ pos ∧ c.id ≠ id := by
  have free : ¬ (c.id = id ∨ c.position = pos) := by
    intro hit
    have bad : (cs.any fun z => z.id == id || z.position == pos) = true :=
      List.any_eq_true.mpr ⟨c,hc,by simpa only [Bool.or_eq_true,beq_iff_eq] using hit⟩
    rw [bad] at h
    contradiction
  exact ⟨fun e => free (.inr e),fun e => free (.inl e)⟩

theorem Pool.lookup {p : RxPost} (h : Pool d x) (hq : x.rx = some q)
    (hp : selectPost cfg x q rank = some p) :
    d.rxPoolHasId (RxPost.id p) = true ∧ q.head < q.posted ∧
    (Targets cfg d → q.cqBase = cfg.dmaBase + 0x5000 ∧ q.depth = 256 ∧
      Published d (RxPost.position p) (RxPost.id p) ∧
      RxPost.addr p = cfg.dmaBase + 0x10000 + RxPost.id p * 2048 ∧ RxPost.bufLen p = 2048) := by
  dsimp only [selectPost] at hp
  obtain ⟨live,rest⟩ := passed hp
  obtain ⟨⟨pos,data⟩,lookup,valid⟩ := selected rest
  obtain ⟨bound,checks⟩ := passed valid
  obtain ⟨_,free⟩ := passed checks
  obtain ⟨clear,result⟩ := passed free
  obtain rfl := Option.some.inj result
  have mem : (pos,data) ∈ d.ctrl.rxPool := h.subset (List.mem_of_getElem? lookup)
  have present : d.rxPoolHasId (field ⟨data⟩ 4 2) = true :=
    List.any_eq_true.mpr ⟨_,mem,beq_iff_eq.mpr rfl⟩
  refine ⟨present,?_,?_⟩
  · unfold liveRx at live
    split at live
    · contradiction
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at live
      exact live.1.1.1.2
  intro targets
  obtain ⟨q₀,h₀,posted,_,cq,depth⟩ := h.queue q hq
  obtain ⟨dma,base,sz⟩ := targets.queue (List.ne_nil_of_mem mem) q₀ h₀
  obtain ⟨small,size,_,len,_,addr⟩ := targets.wires mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at bound
  refine ⟨?_,depth.symm.trans sz,⟨present,?_⟩,?_,len⟩
  · rw [← cq,base,dma]; rfl
  · exact ⟨small,⟨_,h₀,posted.symm ▸ bound.1⟩,
      ⟨data,mem,size,bytes_of_id size small rfl⟩,
      fun c hc => noclash clear c (h.pending hc)⟩
  · rw [dma]; exact addr

theorem Pool.selection {p : RxPost} (h : Pool d x) (targets : Targets cfg d) (hq : x.rx = some q)
    (hp : selectPost cfg x q rank = some p) :
    q.cqBase = cfg.dmaBase + 0x5000 ∧ q.depth = 256 ∧ q.head < q.posted ∧
    Published d (RxPost.position p) (RxPost.id p) ∧
    RxPost.addr p = cfg.dmaBase + 0x10000 + RxPost.id p * 2048 ∧ RxPost.bufLen p = 2048 := by
  obtain ⟨_,post,loc⟩ := h.lookup hq hp
  obtain ⟨base,depth,pub,addr,len⟩ := loc targets
  exact ⟨base,depth,post,pub,addr,len⟩

end Kernel.Proofs.Direct.RxPost
