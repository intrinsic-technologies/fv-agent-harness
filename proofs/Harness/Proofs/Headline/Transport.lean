import Harness.Proofs.Headline.Wire

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Harness.Proofs.Headline

open Harness.Spec.Headline JobChannel.HTTPS.Agent
open JobChannel (Bytes)

def ExtendsStreams (a b : TransportStreams) : Prop :=
  ∀ (i : Nat) (bytes : Bytes), a[i]? = some bytes → ∃ later, b[i]? = some later ∧ bytes <+: later

theorem ExtendsStreams.refl (a : TransportStreams) : ExtendsStreams a a :=
  fun _ bytes h => ⟨bytes,h,List.prefix_rfl⟩

theorem ExtendsStreams.trans {a b c : TransportStreams} (h : ExtendsStreams a b)
    (g : ExtendsStreams b c) : ExtendsStreams a c := by
  intro i bytes atI
  obtain ⟨bs,mid,first⟩ := h i bytes atI
  obtain ⟨cs,last,second⟩ := g i bs mid
  exact ⟨cs,last,first.trans second⟩

theorem extendLast (done : TransportStreams) (last more : Bytes) :
    ExtendsStreams (done ++ [last]) (done ++ [last ++ more]) := by
  intro i bs atI
  by_cases prior : i < done.length
  · rw [List.getElem?_append_left prior] at atI ⊢
    exact ⟨bs,atI,List.prefix_rfl⟩
  have ge := Nat.le_of_not_lt prior
  have lt := (List.getElem?_eq_some_iff.mp atI).choose
  rw [List.length_append, List.length_singleton] at lt
  have eq : i = done.length := by omega
  subst i
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at atI ⊢
  have same : last = bs := Option.some.inj atI
  subst bs
  exact ⟨last ++ more,rfl,List.prefix_append _ _⟩

private def streams (opens : List (List Bytes)) : TransportStreams :=
  (opens.reverse.map List.reverse).map List.flatten

private theorem newStream (opens : List (List Bytes)) :
    ExtendsStreams (streams opens) (streams ([] :: opens)) := by
  intro i bytes atI
  have eq : streams ([] :: opens) = streams opens ++ [[]] := by
    simp [streams]
  rw [eq]
  exact ⟨bytes,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atI).choose, atI],
    List.prefix_rfl⟩

private theorem moreData (opens : List (List Bytes)) (bytes : Bytes) :
    ExtendsStreams (streams opens) (streams ((bytes :: opens.headD []) :: opens.drop 1)) := by
  cases opens with
  | nil =>
    intro i bs h
    simp [streams] at h
  | cons active done =>
    change ExtendsStreams (streams (active :: done)) (streams ((bytes :: active) :: done))
    simpa [streams] using extendLast (streams done) active.reverse.flatten bytes

private theorem observe_extends (r : KernelRun) (t : Nat) (opens : List (List Bytes)) :
    ExtendsStreams (streams opens) (streams (observeTransport r t opens)) := by
  unfold observeTransport
  split
  · exact newStream _
  split
  · exact moreData _ _
  · exact .refl _

private theorem transport_step (r : KernelRun) (k n : Nat) :
    ExtendsStreams (tlsTransportOut r k n) (tlsTransportOut r k (n+1)) := by
  unfold tlsTransportOut tlsTransportBuffers
  rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact observe_extends r (k+n) _

theorem transport_extends (r : KernelRun) (k : Nat) {n m : Nat} (le : n ≤ m) :
    ExtendsStreams (tlsTransportOut r k n) (tlsTransportOut r k m) := by
  induction le with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (transport_step _ _ _)

private def slice (out : TransportStreams) (i offset size : Nat) : Option Bytes :=
  if size = 0 then some [] else do
    let stream ← out[i]?
    guard (offset + size ≤ stream.length)
    pure ((stream.drop offset).take size)

private theorem slice_extends {a b : TransportStreams} {i offset size : Nat} {payload : Bytes}
    (more : ExtendsStreams a b) (ok : slice a i offset size = some payload) :
    slice b i offset size = some payload := by
  unfold slice at ok ⊢
  by_cases zero : size = 0
  · rw [ite_eq_left zero] at ok ⊢
    exact ok
  rw [ite_eq_right zero] at ok ⊢
  obtain ⟨bytes,atI,found⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨later,next,sub⟩ := more i bytes atI
  apply Option.bind_eq_some_iff.mpr
  refine ⟨later,next,?_⟩
  by_cases room : offset + size ≤ bytes.length
  · have bigger := Nat.le_trans room sub.length_le
    simp only [guard, room, bigger, ite_true, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def] at found ⊢
    obtain ⟨tail,rfl⟩ := sub
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    exact found
  · simp [guard,room] at found
    change none = some payload at found
    contradiction

private def finish {α : Type} (out : TransportStreams) (i offset size : Nat)
    (syn : Bool) (valid : Prop) [Decidable valid] (build : Bytes → α) : Option α := do
  if syn then guard valid
  let payload ← if size = 0 then some [] else do
    let stream ← out[i]?
    guard (offset + size ≤ stream.length)
    pure ((stream.drop offset).take size)
  pure (build payload)

private theorem finish_eq {α : Type} (out : TransportStreams) (i offset size : Nat)
    (syn : Bool) (valid : Prop) [Decidable valid] (build : Bytes → α) :
    finish out i offset size syn valid build =
      ((if syn then guard valid else some ()) >>= fun _ =>
        slice out i offset size >>= fun p => some (build p)) := by
  cases syn <;> by_cases hv : valid <;> by_cases hs : size = 0 <;>
    simp [finish, slice, guard, hv, hs, Option.bind_assoc]

private theorem finish_extends {α : Type} {a b : TransportStreams} {res : α}
    (more : ExtendsStreams a b) (i offset size : Nat) (syn : Bool)
    (valid : Prop) [Decidable valid] (build : Bytes → α)
    (ok : finish a i offset size syn valid build = some res) :
    finish b i offset size syn valid build = some res := by
  rw [finish_eq] at ok ⊢
  obtain ⟨z,hz,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨payload,part,eq⟩ := Option.bind_eq_some_iff.mp rest
  exact Option.bind_eq_some_iff.mpr ⟨z,hz,
    Option.bind_eq_some_iff.mpr ⟨payload,slice_extends more part,eq⟩⟩

open Kernel.Spec.PacketFilter

theorem assembleFrame_extends {a b : TransportStreams} {cursor : TcpCursor}
    {row : List (Option UInt8)} {result : TcpCursor × ByteArray} (more : ExtendsStreams a b)
    (ok : assembleFrame a cursor row = some result) :
    assembleFrame b cursor row = some result := by
  unfold assembleFrame at ok ⊢
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
  refine Option.bind_eq_some_iff.mpr ⟨x,hx,?_⟩
  obtain ⟨y,hy,rest⟩ := Option.bind_eq_some_iff.mp rest
  refine Option.bind_eq_some_iff.mpr ⟨y,hy,?_⟩
  let clear := row.map fun b => b.getD 0
  let f : ByteArray := ⟨clear.toArray⟩
  let start := 34 + 4 * (byteAt f 46 >>> 4).toNat
  let size := row.length - start
  let syn := byteAt f 47 &&& 2 != 0
  let seq := loadBe32 f 38
  let port := loadBe16 f 34
  let next : TcpCursor := if syn && !cursor.wasSyn then
      ⟨cursor.count + 1, seq + 1, port, true⟩
    else { cursor with wasSyn := syn }
  exact finish_extends more (next.count - 1) (seq - next.first).toNat size syn
    (size = 0 ∧ next.first = seq + 1)
    (fun payload => (next, fixTcpChecksum ⟨(clear.take start ++ payload).toArray⟩)) rest

theorem assembleFrom_extends {a b : TransportStreams} {cursor : TcpCursor}
    {frames : List ByteArray} (more : ExtendsStreams a b)
    (ok : assembleFrom a cursor (trafficPattern frames) = some frames) :
    assembleFrom b cursor (trafficPattern frames) = some frames := by
  induction frames generalizing cursor with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨next,one,rest⟩ := assembleFrom_cons.mp ok
    exact assembleFrom_cons.mpr ⟨next,assembleFrame_extends more one,ih rest⟩

def Supplied (out : TransportStreams) (i offset : Nat) (body : Bytes) : Prop :=
  body = [] ∨ ∃ stream, out[i]? = some stream ∧ offset + body.length ≤ stream.length ∧
    (stream.drop offset).take body.length = body

private theorem supplied_slice {out : TransportStreams} {i offset : Nat} {body : Bytes}
    (h : Supplied out i offset body) : slice out i offset body.length = some body := by
  by_cases empty : body.length = 0
  · rw [List.length_eq_zero_iff.mp empty]
    rfl
  rcases h with h | ⟨stream,atI,fits,eq⟩
  · exact (empty (by rw [h]; rfl)).elim
  simp only [slice,ite_eq_right empty,atI,Option.bind_eq_bind,Option.bind_some,guard,
    fits,ite_true,Option.pure_def,eq]

def cursorAfter (cursor : TcpCursor) (syn : Bool) (seq : UInt32) (port : UInt16) : TcpCursor :=
  if syn && !cursor.wasSyn then ⟨cursor.count + 1,seq + 1,port,true⟩
  else {cursor with wasSyn := syn}

open Kernel.Spec.PacketFilter

theorem assembleFrame_intro (out : TransportStreams) (cursor : TcpCursor)
    (row : List (Option UInt8)) (payload : Bytes) :
    let clear := row.map fun b => b.getD 0
    let f : ByteArray := ⟨clear.toArray⟩
    let start := 34 + 4 * (byteAt f 46 >>> 4).toNat
    let syn := byteAt f 47 &&& 2 != 0
    let seq := loadBe32 f 38
    let port := loadBe16 f 34
    let next := cursorAfter cursor syn seq port
    54 ≤ start → start + payload.length = row.length →
    (next.count > 0 ∧ port = next.source) →
    (syn = true → payload.length = 0 ∧ next.first = seq + 1) →
    Supplied out (next.count - 1) (seq - next.first).toNat payload →
    assembleFrame out cursor row =
      some (next, fixTcpChecksum ⟨(clear.take start ++ payload).toArray⟩) := by
  intro clear f start syn seq port next minSize len good handshake part
  unfold assembleFrame
  refine Option.bind_eq_some_iff.mpr ⟨(),?_,?_⟩
  · change guard (54 ≤ start ∧ start ≤ row.length) = some ()
    rw [guard,ite_eq_left (by omega)] <;> rfl
  refine Option.bind_eq_some_iff.mpr ⟨(),?_,?_⟩
  · change guard (next.count > 0 ∧ port = next.source) = some ()
    rw [guard,ite_eq_left good] <;> rfl
  let build := fun (p : Bytes) =>
    (next, fixTcpChecksum ⟨(clear.take start ++ p).toArray⟩)
  change finish out (next.count - 1) (seq - next.first).toNat (row.length - start)
    syn (row.length - start = 0 ∧ next.first = seq + 1) build = some (build payload)
  rw [show row.length - start = payload.length by omega,finish_eq]
  refine Option.bind_eq_some_iff.mpr ⟨(),?_,Option.bind_eq_some_iff.mpr
    ⟨payload,supplied_slice part,rfl⟩⟩
  by_cases hs : syn = true
  · rw [ite_eq_left hs,guard,ite_eq_left (handshake hs)] <;> rfl
  · rw [ite_eq_right hs]

end Harness.Proofs.Headline
