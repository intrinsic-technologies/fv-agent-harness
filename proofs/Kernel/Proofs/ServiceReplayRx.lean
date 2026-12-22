import Kernel.Proofs.ServiceReplay
import Kernel.Proofs.RxPostParts
import Kernel.Proofs.ServicePair

namespace Kernel.Proofs.Direct.Service.Replay
open X86.Machine Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
openEnaInternals
openEnaReplay
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Config} {m : Ram} {s : Step cfg m} {d : Device} {q : IoQueue}

theorem aperture (dma : cfg.dma = c6iMetalLayout.nicDma) {a : Nat}
    (lo : 0x1600000 ≤ a) (hi : a < 0x1a00000) :
    cfg.writable (BitVec.ofNat 64 a) := by
  left
  rw [dma]
  change 0x1600000 ≤ (BitVec.ofNat 64 a).toNat ∧ (BitVec.ofNat 64 a).toNat < 0x1a00000
  rw [addr_nat (by omega)]
  exact ⟨lo,hi⟩

theorem insideDma (dma : cfg.dma = c6iMetalLayout.nicDma) {a len : Nat}
    (lo : 0x1600000 ≤ a) (hi : a + len ≤ 0x1a00000) : cfg.inDma a len = true := by
  unfold Config.inDma Config.dmaEnd Config.dmaBase
  rw [dma]
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true lo,decide_eq_true hi⟩

private theorem rxLive (dma : cfg.dma = c6iMetalLayout.nicDma) (dev : Device)
    (base : q.cqBase = enaRxCqBase) (depth : q.depth = 256) :
    Physical.liveRx cfg dev q = liveRx cfg dev q := by
  have fits : cfg.inDma q.cqBase (q.depth * 16) = true := by
    rw [base,depth]
    exact insideDma dma (by decide) (by decide)
  cases hq : q.sqBase <;> simp only [Physical.liveRx,liveRx,hq,ring fits]

private theorem rxCompletion (t : Step cfg m) (c : RxCompletion)
    (dma : cfg.dma = c6iMetalLayout.nicDma)
    (base : q.cqBase = enaRxCqBase) (depth : q.depth = 256) :
    Physical.writeRxCq (erase t) q c = erase (writeRxCq t q c) := by
  have lo : 0x1605000 ≤ ringEntry q.cqBase q.depth 16 q.head := by
    rw [base,ringEntry]
    exact Nat.le_add_right _ _
  have hi : ringEntry q.cqBase q.depth 16 q.head + 16 ≤ 0x1606000 := by
    rw [base,depth]
    change 0x1605000 + q.head % 256 * 16 + 16 ≤ 0x1606000
    omega
  dsimp only [Physical.writeRxCq,writeRxCq]
  rw [scalar,scalar,scalar,scalar,scalar,scalar,scalar,setQueue]
  all_goals intro j hj; exact aperture dma (by omega) (by omega)

theorem finish (t : Step cfg m) (i : Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (target : ∀ c u, t.nic.ctrl.pendingRx = some c → t.nic.rx = some u →
      u.cqBase = enaRxCqBase ∧ u.depth = 256) :
    Physical.finishRx (erase t) i = erase (finishRx t i) := by
  cases hc : t.nic.ctrl.pendingRx with
  | none => simp only [Physical.finishRx,finishRx,nic,hc]
  | some c =>
    cases hu : t.nic.rx with
    | none => simp only [Physical.finishRx,finishRx,nic,hc,hu]
    | some u =>
      obtain ⟨base,depth⟩ := target c u hc hu
      simp only [Physical.finishRx,finishRx,nic,hc,hu,rxLive dma _ base depth]
      split
      · rw [ctrl,rxCompletion _ _ dma base depth]
      · rfl

private theorem selection (pool : RxPost.Pool d s.nic)
    (targets : RxPost.Targets cfg d) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (hq : s.nic.rx = some q) (rank : Nat) :
    Physical.selectPost cfg s.nic q rank = selectPost cfg s.nic q rank := by
  by_cases empty : s.nic.ctrl.rxPool = []
  · simp only [Physical.selectPost,selectPost,empty,List.getElem?_nil,bind,Option.bind]
    split <;> split <;> rfl
  obtain ⟨q₀,h₀,_,_,cq,depth⟩ := pool.queue q hq
  have ne : d.ctrl.rxPool ≠ [] := by
    intro h
    exact empty (List.eq_nil_of_subset_nil (h ▸ pool.subset))
  obtain ⟨_,base,sz⟩ := targets.queue ne q₀ h₀
  have live := rxLive dma s.nic (cq.symm.trans base) (depth.symm.trans sz)
  simp only [Physical.selectPost,selectPost,live]
  apply congrArg (Option.bind (guard (liveRx cfg s.nic q) : Option Unit))
  funext _
  cases lookup : s.nic.ctrl.rxPool[rank % s.nic.ctrl.rxPool.length]? with
  | none => rfl
  | some item =>
    obtain ⟨pos,data⟩ := item
    obtain ⟨small,_,_,len,_,addr⟩ := targets.wires (pool.subset (List.mem_of_getElem? lookup))
    have fits : cfg.inDma (field ⟨data⟩ 8 6) (field ⟨data⟩ 0 2) = true := by
      rw [addr,len]
      unfold enaRxBufBase enaDmaBase
      exact insideDma dma (by omega) (by omega)
    simp only [bind,Option.bind_some,fits,Bool.and_true]

private theorem stored {rank off : Nat} {p : RxPost}
    (pool : RxPost.Pool d s.nic) (targets : RxPost.Targets cfg d)
    (dma : cfg.dma = c6iMetalLayout.nicDma)
    (hq : s.nic.rx = some q) (hp : selectPost cfg s.nic q rank = some p)
    (data : ByteArray) (c : DmaCause) (fits : off + data.size ≤ RxPost.bufLen p) :
    Physical.putBytes (erase s) (RxPost.addr p + off) data c =
      erase (putBytes s (RxPost.addr p + off) data c) := by
  obtain ⟨_,_,_,pub,addr,len⟩ := pool.selection targets hq hp
  have small := pub.posted.1
  have base : cfg.dmaBase = 0x1600000 := by rw [Config.dmaBase,dma]; rfl
  refine bytes s _ data c (fun j hj => aperture dma ?_ ?_) <;> omega

private theorem scratch (h : RxPost.Seen d True s) (w : RxWrite)
    (targets : RxPost.Targets cfg d) (dma : cfg.dma = c6iMetalLayout.nicDma) :
    Kernel.Spec.Ena.writeRxBuffer (erase s) w = erase (writeRxBuffer s w) := by
  simp only [Kernel.Spec.Ena.writeRxBuffer,writeRxBuffer,Id.run,pure,nic]
  split
  · rfl
  cases hq : s.nic.rx with
  | none => rfl
  | some q =>
    simp only [selection h.pool targets dma hq]
    cases hp : selectPost cfg s.nic q w.rank with
    | none => rfl
    | some p =>
      dsimp only
      split
      · rfl
      · exact stored (off := w.offset) h.pool targets dma hq hp w.bytes _ (by omega)

private def Same (x : Kernel.Spec.Ena.Step cfg m) (y : Step cfg m) : Prop :=
  x = erase y

private theorem bothInput {α β γ : Type} {R : β → γ → Prop} {x : Option α}
    {f : α → Option β} {g : α → Option γ}
    (step : ∀ a, x = some a → Both R (f a) (g a)) : Both R (x >>= f) (x >>= g) := by
  cases x with
  | none => exact .none
  | some a => exact step a rfl

private theorem bothGuard {β γ : Type} {R : β → γ → Prop} {p : Prop} [Decidable p]
    {f : Unit → Option β} {g : Unit → Option γ}
    (step : p → Both R (f ()) (g ())) :
    Both R ((guard p : Option Unit) >>= f) ((guard p : Option Unit) >>= g) := by
  by_cases h : p
  · simpa only [guard,ite_eq_left h,pure,bind,Option.bind_some] using step h
  · simp only [guard,ite_eq_right h]
    exact .none

private theorem fragment (h : RxPost.Seen d True s)
    (targets : RxPost.Targets cfg d) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (f : ByteArray) (first : Nat) (part : RxPart) (delay : Bool) :
    Both Same (Physical.receivePart (erase s) f first part delay)
      (receivePart s f first part delay) := by
  simp only [Physical.receivePart,receivePart,nic]
  apply bothInput
  intro q hq
  simp only [selection h.pool targets dma hq]
  apply bothInput
  intro p hp
  apply bothGuard
  intro bound
  apply bothGuard
  intro _
  obtain ⟨base,depth,_,_,_,_⟩ := h.pool.selection targets hq hp
  have cq : q.cqBase = enaRxCqBase := by
    rw [base,Config.dmaBase,dma]
    rfl
  have data := stored (off := part.metadata.offset.toNat) h.pool targets dma hq hp
    (f.extract first (first + part.len)) (.payload (RxPost.position p) (RxPost.id p)) (by
      simp only [ByteArray.size_extract]
      simp only [Bool.and_eq_true,decide_eq_true_eq] at bound
      omega)
  simp only [data,ctrl,rxCompletion _ _ dma cq depth]
  repeat' first | exact Both.some rfl | split

private def Progress (d : Device) (x : Kernel.Spec.Ena.Step cfg m × Nat)
    (y : Step cfg m × Nat) : Prop := x.1 = erase y.1 ∧ x.2 = y.2 ∧ RxPost.Seen d True y.1

private theorem keep {α β : Type} {R : α → β → Prop} {a : Option α} {b : Option β}
    (h : Both R a b) : Both (fun x y => R x y ∧ b = some y) a b := by
  cases h with
  | none => exact .none
  | some r => exact .some ⟨r,rfl⟩

private theorem fragments (h : RxPost.Seen d True s)
    (targets : RxPost.Targets cfg d) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (f : ByteArray) (parts : List RxPart) (delay : Bool) :
    Both Same (Physical.receiveParts (erase s) f parts delay)
      (receiveParts s f parts delay) := by
  simp only [Physical.receiveParts,receiveParts,nic]
  apply Both.common
  intro _
  apply Both.bind (R := Progress d)
  · apply forIn_pair (x := (erase s,0)) (y := (s,0)) ⟨rfl,rfl,h⟩
    rintro part ⟨x,first⟩ ⟨y,next⟩ ⟨eq,idx,seen⟩
    change x = erase y at eq
    change first = next at idx
    subst x next
    apply Both.common
    intro _
    apply (keep (fragment seen targets dma f first part delay)).bind
    rintro u v ⟨same,ok⟩
    exact .some (.yield ⟨same,rfl,seen.fragment trivial ok⟩)
  · rintro ⟨x,i⟩ ⟨y,j⟩ ⟨same,idx,_⟩
    change i = j at idx
    subst j
    apply Both.common
    exact fun _ => .some same

private theorem arrival (h : RxPost.Seen d True s)
    (targets : RxPost.Targets cfg d) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (f : ByteArray) (i : Input) :
    Both Same (Physical.receive i (erase s) f) (receive i s f) := by
  simp only [Physical.receive,receive,nic]
  apply Both.common
  intro _
  cases i.rxAction f with
  | ignore => exact .some rfl
  | bufferOnly first count =>
    apply Both.common
    exact fun _ => .some (scratch h _ targets dma)
  | deliver =>
    apply (fragment h targets dma f 0 _ i.splitRx).bind
    rintro _ _ rfl
    exact .some rfl
  | fragments parts =>
    apply (fragments h targets dma f parts i.splitRx).bind
    rintro _ _ rfl
    exact .some rfl

theorem async (targets : RxPost.Targets cfg d) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (r : Ram) (frame : Option ByteArray) (i : Input) :
    Kernel.Spec.Ena.deliverAsyncRx cfg d r frame i = erase (deliverAsyncRx cfg d r frame i) := by
  have scratches : (i.rxWrites.foldl Kernel.Spec.Ena.writeRxBuffer (Physical.start cfg d r) =
        erase (i.rxWrites.foldl writeRxBuffer (start cfg d r))) ∧
      RxPost.Seen d True (i.rxWrites.foldl writeRxBuffer (start cfg d r)) := by
    apply List.foldl_rel (r := fun x y => x = erase y ∧ RxPost.Seen d True y)
      ⟨rfl,RxPost.Seen.init⟩
    rintro w _ _ s ⟨rfl,h⟩
    exact ⟨scratch h w targets dma,h.scratch w⟩
  unfold Kernel.Spec.Ena.deliverAsyncRx deliverAsyncRx
  rw [scratches.1]
  cases frame with
  | none => rfl
  | some f => exact (arrival scratches.2 targets dma f i).getD rfl

end Kernel.Proofs.Direct.Service.Replay
