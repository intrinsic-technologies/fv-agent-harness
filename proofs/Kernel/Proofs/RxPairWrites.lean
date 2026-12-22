import Kernel.Proofs.RunIngressMemory
import Kernel.Proofs.RxPostSelect

namespace Kernel.Proofs.Direct.RxPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

openEnaInternals

inductive Varies (cfg : Ena.Config) : DmaCause → Addr → Prop where
  | payload {pos id off : Nat} (hid : id < 32) (hoff : off < 2048) :
      Varies cfg (.payload pos id)
        (BitVec.ofNat 64 (cfg.dmaBase + 0x10000 + id * 2048 + off))
  | bufferOnly {pos id off : Nat} (hid : id < 32) (hoff : off < 2048) :
      Varies cfg (.bufferOnly pos id)
        (BitVec.ofNat 64 (cfg.dmaBase + 0x10000 + id * 2048 + off))
  | rss {pos id producer j : Nat} (hj : j < 4) :
      Varies cfg (.rxCq pos id producer)
        (BitVec.ofNat 64 (cfg.dmaBase + 0x5000 + producer % 256 * 16 + 8 + j))

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}
  {same : Prop} {initial : Ena.Device}

theorem Varies.excluded {c : DmaCause} {a : Addr} (h : Varies cfg c a)
    (dma : cfg.dma = c6iMetalLayout.nicDma) : RunIngress.Excluded a := by
  have base : cfg.dmaBase = 0x1600000 := by rw [Ena.Config.dmaBase,dma]; rfl
  cases h with
  | payload hid hoff | bufferOnly hid hoff =>
    left
    rw [base]
    unfold PhysRange.contains
    rw [addr_nat (by omega)]
    change (0x1600000 ≤ _ ∧ _ < 0x1a00000) ∧ 0x1610000 ≤ _ ∧ _ < 0x1620000
    omega
  | rss hj =>
    right; right
    unfold IngressHashByte
    rw [base,addr_nat (by omega)]
    change 0x1605000 ≤ _ ∧ _ < 0x1606000 ∧ 8 ≤ (_ - 0x1605000) % 16 ∧
      (_ - 0x1605000) % 16 < 12
    omega

inductive Aligned (cfg : Ena.Config) (same : Prop) : List DmaWrite → List DmaWrite → Prop where
  | nil : Aligned cfg same [] []
  | cons {c : DmaCause} {a : Addr} {v w : UInt8} {xs ys : List DmaWrite}
      (agree : v = w ∨ (¬ same ∧ Varies cfg c a)) (tail : Aligned cfg same xs ys) :
      Aligned cfg same (⟨c,a,v⟩ :: xs) (⟨c,a,w⟩ :: ys)

namespace Aligned
variable {xs ys us vs : List DmaWrite}

theorem append (h : Aligned cfg same xs ys) (k : Aligned cfg same us vs) :
    Aligned cfg same (xs ++ us) (ys ++ vs) := by
  induction h with
  | nil => exact k
  | cons agree _ ih => exact .cons agree ih

theorem reverse (h : Aligned cfg same xs ys) :
    Aligned cfg same xs.reverse ys.reverse := by
  induction h with
  | nil => exact .nil
  | cons agree _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.append (.cons agree .nil)

end Aligned

structure Comparison (cfg : Ena.Config) (initial : Ena.Device) (same : Prop)
    (xs ys : List DmaWrite) : Prop where
  shape : xs.map (fun w => (w.addr,w.cause)) = ys.map (fun w => (w.addr,w.cause))
  eq : same → xs = ys
  aligned : RxPost.Targets cfg initial → Aligned cfg same xs ys

structure Coupled (initial : Ena.Device) (same : Prop) (s : Kernel.Proofs.Checked.Ena.Step cfg m) (t : Kernel.Proofs.Checked.Ena.Step cfg n) : Prop where
  dev : s.nic.nonHash = t.nic.nonHash
  count : s.rxFrames.length = t.rxFrames.length
  frames : same → s.rxFrames = t.rxFrames
  log : Comparison cfg initial same s.journalRev t.journalRev

namespace Coupled

theorem journal (h : Coupled initial same s t) :
    Comparison cfg initial same s.journal t.journal := by
  refine ⟨?_,fun same => congrArg List.reverse (h.log.eq same),
    fun targets => (h.log.aligned targets).reverse⟩
  simp only [Kernel.Proofs.Checked.Ena.Step.journal,List.map_reverse,h.log.shape]

theorem start_pair {d f : Ena.Device} (dev : d.nonHash = f.nonHash) :
    Coupled d same (start cfg d m) (start cfg f n) :=
  ⟨dev,rfl,fun _ => rfl,⟨rfl,fun _ => rfl,fun _ => .nil⟩⟩

theorem byte (h : Coupled initial same s t) (a : Nat) (v w : UInt8) (c : DmaCause)
    (ha : RxPost.Targets cfg initial → v = w ∨ (¬ same ∧ Varies cfg c (BitVec.ofNat 64 a))) (eq : same → v = w) :
    Coupled initial same (putByte s a v c) (putByte t a w c) := by
  dsimp only [putByte]
  split
  · refine ⟨h.dev,h.count,h.frames,⟨congrArg (List.cons _) h.log.shape,?_,
      fun targets => .cons (ha targets) (h.log.aligned targets)⟩⟩
    intro he
    rw [eq he]
    exact congrArg (List.cons _) (h.log.eq he)
  · exact h

theorem scalar (h : Coupled initial same s t) (a len v : Nat) (c : DmaCause) :
    Coupled initial same (putField s a len v c) (putField t a len v c) := by
  unfold putField
  exact List.foldl_rel (r := Coupled initial same) h (fun _ _ _ _ h' => h'.byte _ _ _ _ (fun _ => .inl rfl) (fun _ => rfl))

theorem hash (h : Coupled initial same s t) (q : IoQueue) (pos id x y : Nat)
    (layout : RxPost.Targets cfg initial → q.cqBase = cfg.dmaBase + 0x5000 ∧ q.depth = 256)
    (eq : same → x = y) :
    let a := ringEntry q.cqBase q.depth 16 q.head + 8
    let c := DmaCause.rxCq pos id q.head
    Coupled initial same (putField s a 4 x c) (putField t a 4 y c) := by
  dsimp only [putField,ringEntry]
  apply List.foldl_rel (r := Coupled initial same) h
  intro j hj u v pair
  apply pair.byte
  · intro targets
    by_cases he : same
    · rw [eq he]
      exact .inl rfl
    · obtain ⟨base,depth⟩ := layout targets
      rw [base,depth]
      exact .inr ⟨he,.rss (List.mem_range.mp hj)⟩
  · intro he
    rw [eq he]

theorem bytes (h : Coupled initial same s t) (a : Nat) (x y : ByteArray) (c : DmaCause)
    (size : x.size = y.size) (eq : same → x = y)
    (allowed : RxPost.Targets cfg initial → ∀ j, j < x.size → Varies cfg c (BitVec.ofNat 64 (a+j))) :
    Coupled initial same (putBytes s a x c) (putBytes t a y c) := by
  unfold putBytes
  rw [← size]
  apply List.foldl_rel (r := Coupled initial same) h
  intro j hj u v pair
  apply pair.byte
  · intro targets
    by_cases he : same
    · rw [eq he]
      exact .inl rfl
    · exact .inr ⟨he,allowed targets j (List.mem_range.mp hj)⟩
  · intro he
    rw [eq he]

theorem queue (h : Coupled initial same s t) (q : IoQueue) :
    Coupled initial same (withQueue s false q) (withQueue t false q) :=
  ⟨congrArg (fun d : Ena.Device => {d with rx := some q}) h.dev,h.count,h.frames,h.log⟩

theorem completion (h : Coupled initial same s t) (q : IoQueue) (x y : RxCompletion)
    (layout : RxPost.Targets cfg initial → q.cqBase = cfg.dmaBase + 0x5000 ∧ q.depth = 256)
    (projected : x.nonHash = y.nonHash) (eq : same → x = y) :
    Coupled initial same (writeRxCq s q x) (writeRxCq t q y) := by
  have len := congrArg RxCompletion.len projected
  have id := congrArg RxCompletion.id projected
  have pos := congrArg RxCompletion.position projected
  have offset := congrArg (fun c : RxCompletion => c.metadata.offset) projected
  have reserved := congrArg (fun c : RxCompletion => c.metadata.reserved) projected
  have status := congrArg (fun c : RxCompletion => c.metadata.status) projected
  dsimp only [RxCompletion.nonHash,RxMetadata.nonHash] at len id pos offset reserved status
  dsimp only [writeRxCq]
  rw [len,id,pos,offset,reserved,status]
  apply Coupled.queue
  iterate 4 apply Coupled.scalar
  exact ((h.scalar _ _ _ _).scalar _ _ _ _).hash q _ _ _ _ layout
    (fun he => congrArg (fun c : RxCompletion => c.metadata.hash.toNat) (eq he))

end Coupled
end Kernel.Proofs.Direct.RxPair
