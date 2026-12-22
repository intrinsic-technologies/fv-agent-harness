import Kernel.Proofs.RxPairPart
import Kernel.Proofs.RunIngress
import Kernel.Proofs.RxPostParts

namespace Kernel.Proofs.Direct.RxPair
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Ena
open Service (Both Yields)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}
  {same : Prop} {initial : Ena.Device}

private theorem loop {α β : Type} {R : α → β → Prop}
    {f : RxPart → α → Option (ForInStep α)} {g : RxPart → β → Option (ForInStep β)}
    {x : α} {y : β} {xs ys : List RxPart} (h : R x y)
    (parts : xs.map publicPart = ys.map publicPart) (full : same → xs = ys)
    (step : ∀ a b u v, R u v → publicPart a = publicPart b → (same → a = b) →
      Both (Yields R) (f a u) (g b v)) :
    Both R (forIn xs x f) (forIn ys y g) := by
  induction xs generalizing ys x y with
  | nil =>
    cases ys with
    | nil => exact .some h
    | cons => contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      obtain ⟨head,tail⟩ := List.cons.inj parts
      rw [List.forIn_cons,List.forIn_cons]
      apply (step a b x y h head (fun he => (List.cons.inj (full he)).1)).bind
      rintro _ _ ⟨pair⟩
      exact ih pair tail (fun he => (List.cons.inj (full he)).2)

private theorem withLeft {α β : Type} {R : α → β → Prop}
    {x : Option α} {y : Option β} (h : Both R x y) :
    Both (fun u v => R u v ∧ x = some u) x y := by
  cases h with
  | none => exact .none
  | some rel => exact .some ⟨rel,rfl⟩

private def Offset (initial : Ena.Device) (same : Prop) (x : Kernel.Proofs.Checked.Ena.Step cfg m × Nat) (y : Kernel.Proofs.Checked.Ena.Step cfg n × Nat) : Prop :=
  Coupled initial same x.1 y.1 ∧ RxPost.Seen initial True x.1 ∧ x.2 = y.2

namespace Coupled

theorem fragments (h : Coupled initial same s t) (seen : RxPost.Seen initial True s)
    (f g : ByteArray) (xs ys : List RxPart) (delay : Bool)
    (size : f.size = g.size) (eq : same → f = g)
    (parts : xs.map publicPart = ys.map publicPart) (full : same → xs = ys) :
    Both (Coupled initial same) (receiveParts s f xs delay) (receiveParts t g ys delay) := by
  have len := congrArg List.length parts
  simp only [List.length_map] at len
  simp only [receiveParts,h.pool,len,size]
  apply Both.common
  intro _
  apply Both.bind (R := Offset initial same)
  · apply loop (show Offset initial same (s,0) (t,0) from ⟨h,seen,rfl⟩) parts full
    rintro a b ⟨u,first⟩ ⟨v,next⟩ ⟨hs,prev,he⟩ part exactPart
    change first = next at he
    subst next
    have length := congrArg Kernel.Spec.Ena.RxPart.len part
    have status := congrArg (fun z : RxPart => z.metadata.status) part
    dsimp only [publicPart,RxMetadata.nonHash] at length status
    dsimp only
    rw [length,status]
    apply Both.common
    intro _
    apply (withLeft (hs.fragment prev.pool f g first a b delay size eq part exactPart)).bind
    rintro x y ⟨pair,hx⟩
    exact .some (.yield ⟨pair,prev.fragment trivial hx,rfl⟩)
  · rintro ⟨x,i⟩ ⟨y,j⟩ ⟨pair,_,he⟩
    change i = j at he
    subst j
    apply Both.common
    intro _
    exact .some pair

private theorem marked (h : Coupled initial same s t) {f g : ByteArray} (eq : same → f = g) :
    Coupled initial same { s with rxFrames := [f] } { t with rxFrames := [g] } :=
  ⟨h.dev,rfl,fun he => congrArg (fun x => [x]) (eq he),h.log⟩

private theorem description_size (i : Ena.Input) (f : ByteArray) :
    (i.nonHashDescription f).size = f.size := by
  unfold Ena.Input.nonHashDescription
  split <;> rfl

theorem arrival (h : Coupled initial same s t) (seen : RxPost.Seen initial True s)
    (i : Ena.Input) (f g : ByteArray)
    (desc : i.nonHashDescription f = i.nonHashDescription g) (eq : same → f = g) :
    Both (Coupled initial same) (receive i s f) (receive i t g) := by
  have size := congrArg Kernel.Spec.Ena.RxDescription.size desc
  rw [description_size,description_size] at size
  have reset := congrArg Ena.Device.resetting h.dev
  dsimp only [Ena.Device.nonHash] at reset
  simp only [receive,reset,size]
  apply Both.common
  intro _
  unfold Ena.Input.nonHashDescription at desc
  cases hx : i.rxAction f <;> cases hy : i.rxAction g <;> simp [hx,hy,size] at desc
  · exact .some h
  · obtain ⟨⟨rfl,rfl⟩,choice⟩ := desc
    apply Both.common
    intro _
    rw [choice]
    apply Both.some
    apply h.scratch seen.pool
    · simp only [ByteArray.size_extract,size]
    · intro he
      rw [eq he]
  · obtain ⟨choice,md⟩ := desc
    apply (h.fragment seen.pool f g 0 _ _ i.splitRx size eq _ _).bind
    · exact fun _ _ pair => .some (pair.marked eq)
    · simp only [publicPart,choice,md]
    · intro he
      rw [eq he]
  · apply (h.fragments seen f g _ _ i.splitRx size eq desc _).bind
    · exact fun _ _ pair => .some (pair.marked eq)
    · intro he
      rw [eq he,hy] at hx
      exact Kernel.Spec.Ena.RxAction.fragments.inj hx.symm

end Coupled

variable {d f : Ena.Device} {a b : Option ByteArray}

theorem async_coupled (i : Ena.Input) (dev : d.nonHash = f.nonHash)
    (handle : a.map i.nonHashDescription = b.map i.nonHashDescription) :
    Coupled d (a = b) (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m a i) (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg f n b i) := by
  have scratch : Coupled d (a = b) (i.rxWrites.foldl writeRxBuffer (start cfg d m))
      (i.rxWrites.foldl writeRxBuffer (start cfg f n)) :=
    (List.foldl_rel (r := fun s t => Coupled d (a = b) s t ∧ RxPost.Seen d True s)
      ⟨Coupled.start_pair dev,RxPost.Seen.init⟩
      (fun w _ _ _ pair => ⟨pair.1.scratch pair.2.pool w.rank w.offset w.bytes w.bytes
        rfl (fun _ => rfl),pair.2.scratch w⟩)).1
  unfold Kernel.Proofs.Checked.Ena.deliverAsyncRx
  cases a <;> cases b
  · exact scratch
  · contradiction
  · contradiction
  · exact (scratch.arrival (RxPost.Seen.init.scratches _) i _ _ (Option.some.inj handle) Option.some.inj).getD scratch

theorem «async» {cfg : Ena.Config} {d f : Ena.Device} {m n : Ram} (i : Ena.Input)
    {a b : Option ByteArray} (dev : d.nonHash = f.nonHash)
    (handle : a.map i.nonHashDescription = b.map i.nonHashDescription) :
    let l := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m a i
    let r := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg f n b i
    l.nic.nonHash = r.nic.nonHash ∧ l.rxFrames.length = r.rxFrames.length ∧
    l.journal.map (fun w => (w.addr,w.cause)) = r.journal.map (fun w => (w.addr,w.cause)) := by
  have h := async_coupled (cfg := cfg) (m := m) (n := n) i dev handle
  exact ⟨h.dev,h.count,h.journal.shape⟩

variable {w : InitialWorld} {e : PlatformEnv} {rx : RunIngress.Rx}

variable [Kernel.Proofs.NetworkConfig]

theorem handling (h : RunIngress.Handling w e rx) (k : Nat) :
    (e.rxFrames k).map (e.nicInput k).nonHashDescription =
      (rx k).map (e.nicInput k).nonHashDescription := by
  have matched := h.1 k
  cases ha : e.rxFrames k <;> cases hb : rx k
  · rfl
  · rw [ha,hb] at matched
    exact False.elim matched
  · rw [ha,hb] at matched
    exact False.elim matched
  · exact congrArg some (h.2 k _ _ ha hb)

theorem async_handling (h : RunIngress.Handling w e rx) (k : Nat)
    (dev : d.nonHash = f.nonHash) :
    let l := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m (e.rxFrames k) (e.nicInput k)
    let r := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg f n (rx k) (e.nicInput k)
    l.nic.nonHash = r.nic.nonHash ∧ l.rxFrames.length = r.rxFrames.length ∧
    l.journal.map (fun w => (w.addr,w.cause)) = r.journal.map (fun w => (w.addr,w.cause)) :=
  «async» (e.nicInput k) dev (handling h k)

theorem async_accepted (h : RunIngress.Handling w e rx) (k : Nat)
    (dev : d.nonHash = f.nonHash) {frame : ByteArray}
    (arr : e.rxFrames k = some frame) (ok : RunIngress.accept w frame = true) :
    let l := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m (e.rxFrames k) (e.nicInput k)
    let r := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg f n (rx k) (e.nicInput k)
    l.rxFrames = r.rxFrames ∧ l.journal = r.journal := by
  have same : e.rxFrames k = rx k := by
    have matched := h.1 k
    cases hb : rx k <;> rw [arr,hb] at matched
    · exact False.elim matched
    · rw [arr]
      exact congrArg some (matched.2.resolve_right (fun r => Bool.noConfusion (ok.symm.trans r.1)))
  have pair := async_coupled (cfg := cfg) (m := m) (n := n) (e.nicInput k) dev (handling h k)
  exact ⟨pair.frames same,pair.journal.eq same⟩

end Kernel.Proofs.Direct.RxPair
