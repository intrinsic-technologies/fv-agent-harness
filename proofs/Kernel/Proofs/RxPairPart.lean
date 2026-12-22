import Kernel.Proofs.RxPairWrites
import Kernel.Proofs.ServicePair

namespace Kernel.Proofs.Direct.RxPair
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open Service (Both)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}
  {same : Prop} {initial : Ena.Device}

private theorem toList_map (o : Option RxCompletion) :
    (o.map RxCompletion.nonHash).toList = o.toList.map RxCompletion.nonHash := by
  cases o <;> rfl

private theorem select_erase (cfg : Ena.Config) (d : Ena.Device) (q : IoQueue) (rank : Nat) :
    selectPost cfg d.nonHash q rank = selectPost cfg d q rank := by
  have check (id pos : Nat) :
      (d.nonHash.ctrl.pendingRx.toList ++ d.nonHash.ctrl.rxBacklog).any
        (fun c => c.id == id || c.position == pos) =
      (d.ctrl.pendingRx.toList ++ d.ctrl.rxBacklog).any
        (fun c => c.id == id || c.position == pos) := by
    dsimp only [Ena.Device.nonHash]
    rw [toList_map,← List.map_append,List.any_map]
    rfl
  simp only [selectPost,check]
  rfl

private theorem chosen {α β γ : Type} {R : β → γ → Prop} (x : Option α)
    {f : α → Option β} {g : α → Option γ}
    (k : ∀ a, x = some a → Both R (f a) (g a)) : Both R (x >>= f) (x >>= g) := by
  cases x with
  | none => exact .none
  | some a => exact k a rfl

private theorem checked {β γ : Type} {R : β → γ → Prop} {p : Prop} [Decidable p]
    {f : Unit → Option β} {g : Unit → Option γ}
    (k : p → Both R (f ()) (g ())) :
    Both R ((guard p : Option Unit) >>= f) ((guard p : Option Unit) >>= g) := by
  by_cases hp : p
  · simpa [guard,hp] using k hp
  · simp only [guard,hp,↓reduceIte]
    exact .none

private def clear (u : ControllerState) : ControllerState :=
  { u with
    pendingRx := u.pendingRx.map RxCompletion.nonHash
    rxBacklog := u.rxBacklog.map RxCompletion.nonHash }

private theorem erasePost {u v : ControllerState} (h : clear u = clear v) (i : Nat) :
    clear {u with rxPool := u.rxPool.eraseIdx i} =
      clear {v with rxPool := v.rxPool.eraseIdx i} :=
  congrArg (fun z : ControllerState => {z with rxPool := z.rxPool.eraseIdx i}) h

private theorem pending {u v : ControllerState} {x y : RxCompletion}
    (h : clear u = clear v) (hc : x.nonHash = y.nonHash) :
    clear {u with pendingRx := some x} = clear {v with pendingRx := some y} := by
  change {clear u with pendingRx := some x.nonHash} = {clear v with pendingRx := some y.nonHash}
  rw [h,hc]

private theorem backlog {u v : ControllerState} {x y : RxCompletion}
    (h : clear u = clear v) (hc : x.nonHash = y.nonHash) :
    clear {u with rxBacklog := u.rxBacklog ++ [x]} =
      clear {v with rxBacklog := v.rxBacklog ++ [y]} := by
  have eq := congrArg
    (fun z : ControllerState => {z with rxBacklog := z.rxBacklog ++ [x.nonHash]}) h
  simp only [clear,List.map_append,List.map_cons,List.map_nil,hc] at eq ⊢
  exact eq

def publicPart (x : RxPart) : RxPart := {x with metadata := x.metadata.nonHash}

namespace Coupled

theorem rx (h : Coupled initial same s t) : s.nic.rx = t.nic.rx := by
  have e := congrArg Ena.Device.rx h.dev
  exact e

theorem pool (h : Coupled initial same s t) : s.nic.ctrl.rxPool = t.nic.ctrl.rxPool := by
  have e := congrArg (fun d : Ena.Device => d.ctrl.rxPool) h.dev
  exact e

private theorem control (h : Coupled initial same s t) : clear s.nic.ctrl = clear t.nic.ctrl :=
  congrArg Ena.Device.ctrl h.dev

private theorem set_control (h : Coupled initial same s t) {u v : ControllerState}
    (hc : clear u = clear v) : Coupled initial same (withCtrl s u) (withCtrl t v) := by
  refine ⟨?_,h.count,h.frames,h.log⟩
  change {s.nic.nonHash with ctrl := clear u} = {t.nic.nonHash with ctrl := clear v}
  rw [h.dev,hc]

private theorem select (h : Coupled initial same s t) (q : IoQueue) (r : Nat) :
    selectPost cfg s.nic q r = selectPost cfg t.nic q r := by
  rw [← select_erase cfg s.nic,← select_erase cfg t.nic,h.dev]

theorem scratch (h : Coupled initial same s t) (pool : RxPost.Pool initial s.nic)
    (rank off : Nat) (x y : ByteArray)
    (size : x.size = y.size) (eq : same → x = y) :
    Coupled initial same (writeRxBuffer s ⟨rank,off,x⟩) (writeRxBuffer t ⟨rank,off,y⟩) := by
  simp only [writeRxBuffer,Id.run,pure,size,← h.rx,← h.select]
  split
  · exact h
  · split
    · rename_i q hq
      split
      · rename_i p hp
        split
        · exact h
        · rename_i bound
          apply h.bytes _ _ _ _ size eq
          intro targets j hj
          obtain ⟨_,_,_,pub,addr,len⟩ := pool.selection targets hq hp
          rw [addr,Nat.add_assoc _ off j]
          rw [len] at bound
          exact .bufferOnly pub.posted.1 (by omega)
      · exact h
    · exact h

private theorem queueLengths (h : Coupled initial same s t) :
    s.nic.ctrl.pendingRx.toList.length = t.nic.ctrl.pendingRx.toList.length ∧
    s.nic.ctrl.rxBacklog.length = t.nic.ctrl.rxBacklog.length ∧
    s.nic.ctrl.pendingRx.isSome = t.nic.ctrl.pendingRx.isSome := by
  have p := congrArg ControllerState.pendingRx h.control
  have b := congrArg ControllerState.rxBacklog h.control
  dsimp only [clear] at p b
  have plen := congrArg (fun x : Option RxCompletion => x.toList.length) p
  have blen := congrArg List.length b
  have existsRx := congrArg Option.isSome p
  simp only [toList_map,List.length_map,Option.isSome_map] at plen blen existsRx
  exact ⟨plen,blen,existsRx⟩

theorem fragment (h : Coupled initial same s t) (pool : RxPost.Pool initial s.nic)
    (f g : ByteArray) (first : Nat)
    (x y : RxPart) (delay : Bool)
    (size : f.size = g.size) (eq : same → f = g)
    (part : publicPart x = publicPart y) (exactPart : same → x = y) :
    Both (Coupled initial same) (receivePart s f first x delay) (receivePart t g first y delay) := by
  have rank := congrArg Kernel.Spec.Ena.RxPart.rank part
  have len := congrArg Kernel.Spec.Ena.RxPart.len part
  have offset := congrArg (fun z : RxPart => z.metadata.offset) part
  dsimp only [publicPart,RxMetadata.nonHash] at rank len offset
  have md : x.metadata.nonHash = y.metadata.nonHash := congrArg Kernel.Spec.Ena.RxPart.metadata part
  have full : same → x.metadata = y.metadata := fun he => congrArg Kernel.Spec.Ena.RxPart.metadata (exactPart he)
  obtain ⟨plen,blen,existsRx⟩ := h.queueLengths
  simp only [receivePart,← h.rx,rank,← h.select,len,offset,size,plen,blen,existsRx]
  apply chosen
  intro q hq
  apply chosen
  intro p hp
  obtain ⟨_,_,loc⟩ := pool.lookup hq hp
  apply checked
  intro bound
  apply Both.common
  intro _
  let producer := q.head + t.nic.ctrl.pendingRx.toList.length + t.nic.ctrl.rxBacklog.length
  let completionAt (a : RxMetadata) : RxCompletion :=
    ⟨RxPost.id p,y.len,a,RxPost.position p,first,producer⟩
  have hc : (completionAt x.metadata).nonHash = (completionAt y.metadata).nonHash :=
    congrArg completionAt md
  have heq : same → completionAt x.metadata = completionAt y.metadata :=
    fun he => congrArg completionAt (full he)
  have ctrl := erasePost h.control (RxPost.index p)
  have payload : Coupled initial same
      (putBytes s (RxPost.addr p + y.metadata.offset.toNat) (f.extract first (first+y.len))
        (.payload (RxPost.position p) (RxPost.id p)))
      (putBytes t (RxPost.addr p + y.metadata.offset.toNat) (g.extract first (first+y.len))
        (.payload (RxPost.position p) (RxPost.id p))) := by
    apply h.bytes
    · simp only [ByteArray.size_extract,size]
    · intro he
      rw [eq he]
    · intro targets j hj
      obtain ⟨_,_,pub,addr,bufLen⟩ := loc targets
      rw [bufLen] at bound
      rw [addr,Nat.add_assoc _ y.metadata.offset.toNat j]
      simp only [ByteArray.size_extract] at hj
      simp only [Bool.and_eq_true,decide_eq_true_eq] at bound
      exact .payload pub.posted.1 (by omega)
  split
  · exact .some (payload.set_control ctrl)
  · split
    · exact .some (payload.set_control (backlog ctrl hc))
    · split
      · exact .some (payload.set_control (pending ctrl hc))
      · exact .some ((payload.set_control ctrl).completion q _ _
          (fun targets => ⟨(loc targets).1,(loc targets).2.1⟩) hc heq)

end Coupled
end Kernel.Proofs.Direct.RxPair
