import Harness.Spec.Channel.Harness.Transfer

/-!
All indices model the bounded, non-overflowing arithmetic of the guest. The proofs
concern an executable array model, independent of the compiler.
-/
set_option autoImplicit false
namespace JobChannel.Harness

structure Ring where
  head : Nat
  used : Nat
  atIndex : Nat → UInt8
  reader : Bool
  writer : Bool

namespace Ring
variable (r : Ring)

def empty : Ring := ⟨0,0,fun _ => 0,true,true⟩

def Bounded : Prop := r.head < chunkMax ∧ r.used ≤ chunkMax

def index (i : Nat) := (r.head + i) % chunkMax
def offset (k : Nat) := (k + chunkMax - r.head) % chunkMax

def peek (n : Nat) : Bytes :=
  List.ofFn fun i : Fin n => r.atIndex (r.index i.val)

def queue : Queue := ⟨r.peek r.used,r.reader,r.writer⟩

theorem in_range (i : Nat) : r.index i < chunkMax := Nat.mod_lt _ (by decide)

theorem locate (ok : r.Bounded) {i : Nat} (bound : i < chunkMax) :
    r.offset (r.index i) = i := by
  unfold Bounded at ok
  unfold index offset
  unfold chunkMax at *
  omega

theorem advance (n i : Nat) :
    (r.index n + i) % chunkMax = r.index (n+i) := by
  unfold index
  rw [Nat.mod_add_mod,Nat.add_assoc]

def store (b : Bytes) : Ring :=
  {r with used := r.used + b.length
          atIndex := fun k =>
            let i := r.offset k
            if r.used ≤ i ∧ i < r.used + b.length then b[i - r.used]?.getD 0
            else r.atIndex k}

def discard (n : Nat) : Ring :=
  {r with head := r.index n, used := r.used - n,
          atIndex := fun k => if r.offset k < n then 0 else r.atIndex k}

theorem peek_take (n : Nat) (h : n ≤ r.used) :
    r.peek n = r.queue.data.take n := by
  apply List.ext_getElem
  · simp [queue,peek,Nat.min_eq_left h]
  · intro i _ _
    simp [queue,peek]

theorem store_fifo (ok : r.Bounded) (b : Bytes) (fits : r.used + b.length ≤ chunkMax) :
    (r.store b).queue.data = r.queue.data ++ b := by
  apply List.ext_getElem
  · simp [store,queue,peek]
  · intro i h _
    simp only [queue,peek,List.length_ofFn,store] at h
    have pos := r.locate ok (by omega : i < chunkMax)
    by_cases earlier : i < r.used
    · rw [List.getElem_append_left (by simpa [queue,peek] using earlier)]
      simp only [queue,peek,List.getElem_ofFn]
      change (r.store b).atIndex (r.index i) = _
      simp [store,pos,Nat.not_le_of_gt earlier]
    · have valid : i - r.used < b.length := by omega
      rw [List.getElem_append_right (by simp [queue,peek]; omega)]
      simp only [queue,peek,List.getElem_ofFn,List.length_ofFn]
      change (r.store b).atIndex (r.index i) = _
      simp [store,pos,Nat.le_of_not_gt earlier,h,List.getElem?_eq_getElem valid]

theorem discard_fifo (ok : r.Bounded) (n : Nat) :
    (r.discard n).queue.data = r.queue.data.drop n := by
  apply List.ext_getElem
  · simp [queue,discard,peek]
  · intro i h _
    simp only [queue,peek,List.length_ofFn,discard] at h
    simp only [queue,peek,List.getElem_drop,List.getElem_ofFn]
    change (r.discard n).atIndex ((r.index n + i) % chunkMax) = r.atIndex (r.index (n+i))
    have limit := ok.2
    rw [r.advance]
    simp [discard,r.locate ok (by omega : n+i < chunkMax),Nat.not_lt_of_ge (Nat.le_add_right n i)]

def read (n : Nat) : Ring × Outcome × Bytes :=
  let want := min n chunkMax
  if want = 0 then (r,.returned 0,[])
  else if r.used = 0 then (r,if r.writer then .park else .returned 0,[])
  else
    let k := min want r.used
    (r.discard k,.returned k,r.peek k)

def write (b : Bytes) : Ring × Outcome :=
  let part := b.take chunkMax
  if !r.reader then (r,.returned (-32))
  else if chunkMax < r.used + part.length then (r,.park)
  else (r.store part,.returned part.length)

theorem read_refines (ok : r.Bounded) (n : Nat) :
    (r.read n).1.Bounded ∧
    ((r.read n).1.queue,(r.read n).2) = readPipe r.queue n := by
  have len : r.queue.data.length = r.used := by simp [queue,peek]
  have emp : r.queue.data.isEmpty = true ↔ r.used = 0 := by
    rw [List.isEmpty_iff_length_eq_zero,len]
  simp only [read,readPipe,emp]
  split
  · exact ⟨ok,rfl⟩
  split
  · exact ⟨ok,rfl⟩
  let want := min n chunkMax
  have le := Nat.min_le_right want r.used
  have take : r.peek (min want r.used) = r.queue.data.take want := by
    rw [r.peek_take _ le]
    by_cases small : want ≤ r.used
    · rw [Nat.min_eq_left small]
    · rw [Nat.min_eq_right (by omega : r.used ≤ want)]
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  have drop : r.queue.data.drop (min want r.used) = r.queue.data.drop want := by
    by_cases small : want ≤ r.used
    · rw [Nat.min_eq_left small]
    · rw [Nat.min_eq_right (by omega : r.used ≤ want)]
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
  have eq : (r.discard (min want r.used)).queue = {r.queue with data := r.queue.data.drop want} := by
    have fifo := (r.discard_fifo ok (min want r.used)).trans drop
    exact congrArg (fun data => Queue.mk data r.reader r.writer) fifo
  have bounded : (r.discard (min want r.used)).Bounded :=
    ⟨r.in_range _,Nat.le_trans (Nat.sub_le _ _) ok.2⟩
  refine ⟨bounded,?_⟩
  dsimp only [want] at eq take
  simp only [eq,take,List.length_take,len]

theorem write_refines (ok : r.Bounded) (b : Bytes) :
    (r.write b).1.Bounded ∧
    ((r.write b).1.queue,(r.write b).2) = writePipe r.queue b := by
  have len : r.queue.data.length = r.used := by simp [queue,peek]
  simp only [write,writePipe, len, show r.queue.reader = r.reader from rfl]
  split
  · exact ⟨ok,rfl⟩
  split
  · exact ⟨ok,rfl⟩
  rename_i h
  have valid := Nat.le_of_not_gt h
  have eq := congrArg (fun data => Queue.mk data r.reader r.writer)
    (r.store_fifo ok _ valid)
  exact ⟨⟨ok.1,valid⟩,congrArg (fun q => (q,Outcome.returned (b.take chunkMax).length)) eq⟩

end Ring
end JobChannel.Harness
