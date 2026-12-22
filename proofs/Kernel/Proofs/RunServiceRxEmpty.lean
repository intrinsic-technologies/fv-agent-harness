import Kernel.Proofs.ServiceOpen

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

private theorem guarded_default {α : Type} {u : Option Unit} {k : Unit → Option α}
    {a : α} (present : (k ()).getD a = a) : (u >>= k).getD a = a := by
  cases u with
  | none => rfl
  | some x => cases x; exact present

theorem rx_unavailable_async {d : Ena.Device} {cfg : Ena.Config}
    (no : ∀ q, d.rx = some q → ∀ rank, selectPost cfg d q rank = none)
    (m : Ram) (f : Option ByteArray) (i : Ena.Input) :
    Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m f i = beginStep cfg d m := by
  let s := start cfg d m
  have scratch (w : RxWrite) : writeRxBuffer s w = s := by
    simp only [writeRxBuffer,Id.run,pure]
    split
    · rfl
    · split
      · rename_i q hq
        rw [show selectPost cfg s.nic q w.rank = none from no q hq w.rank]
      · rfl
  have all (ws : List RxWrite) : ws.foldl writeRxBuffer s = s := by
    induction ws with
    | nil => rfl
    | cons w ws ih => rw [List.foldl_cons,scratch,ih]
  have part (frame : ByteArray) (p : RxPart) (delay : Bool) :
      receivePart s frame 0 p delay = none := by
    simp only [receivePart]
    cases hq : s.nic.rx with
    | none => rfl
    | some q =>
      simp only [bind,Option.bind_some,
        show selectPost cfg s.nic q p.rank = none from no q hq p.rank]
      rfl
  have parts (frame : ByteArray) (ps : List RxPart) (delay : Bool) :
      receiveParts s frame ps delay = none := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      simp only [receiveParts,List.forIn_cons,part,guard]
      repeat' first | rfl | split
  unfold Kernel.Proofs.Checked.Ena.deliverAsyncRx
  rw [all]
  cases f with
  | none => rfl
  | some frame =>
    change (receive i s frame).getD s = s
    simp only [receive]
    apply guarded_default
    cases i.rxAction frame with
    | ignore => rfl
    | bufferOnly _ _ =>
      apply guarded_default
      exact scratch _
    | deliver => simp only [part]; rfl
    | fragments ps => simp only [parts]; rfl

theorem rx_empty_async {d : Ena.Device} (pool : d.ctrl.rxPool = [])
    (cfg : Ena.Config) (m : Ram) (f : Option ByteArray) (i : Ena.Input) :
    Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m f i = beginStep cfg d m := by
  apply rx_unavailable_async
  intro q _ rank
  simp only [selectPost,pool]
  cases liveRx cfg d q <;> rfl

end Kernel.Proofs.Direct
