import Kernel.Proofs.Memory
import Kernel.Proofs.ServiceOpen

namespace Kernel.Proofs.Direct.RxPair
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}

private abbrev ioCause : DmaCause → Prop
  | .payload .. | .bufferOnly .. => False
  | _ => True

private def ControlLog (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop :=
  ∀ w ∈ s.journalRev, ioCause w.cause

namespace ControlLog

private theorem fold {α : Type} (h : ControlLog s) {xs : List α}
    {f : Kernel.Proofs.Checked.Ena.Step cfg m → α → Kernel.Proofs.Checked.Ena.Step cfg m}
    (step : ∀ t, ControlLog t → ∀ a, ControlLog (f t a)) : ControlLog (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons a xs ih => exact ih (step s h a)

private theorem byte (h : ControlLog s) (a : Nat) (v : UInt8) {c : DmaCause}
    (ok : ioCause c) : ControlLog (putByte s a v c) := by
  dsimp only [putByte]
  split
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | mem
    · exact ok
    · exact h w mem
  · exact h

private theorem field (h : ControlLog s) (a len v : Nat) {c : DmaCause}
    (ok : ioCause c) : ControlLog (putField s a len v c) :=
  h.fold fun _ ht _ => ht.byte _ _ ok

private theorem bytes (h : ControlLog s) (a : Nat) (data : ByteArray) {c : DmaCause}
    (ok : ioCause c) : ControlLog (putBytes s a data c) :=
  h.fold fun _ ht _ => ht.byte _ _ ok

private theorem reg (h : ControlLog s) (a v : Nat) : ControlLog (setReg s a v) :=
  h.field _ _ _ trivial

private theorem ctrl (h : ControlLog s) (u : ControllerState) : ControlLog (withCtrl s u) := h

private theorem queue (h : ControlLog s) (tx : Bool) (q : IoQueue) :
    ControlLog (withQueue s tx q) := h

private theorem device (h : ControlLog s) (d : Ena.Device) :
    ControlLog {s with nic := d} := h

private theorem branch {p : Prop} [Decidable p] {t : Kernel.Proofs.Checked.Ena.Step cfg m}
    (h : ControlLog s) (g : ControlLog t) : ControlLog (if p then s else t) := by
  split <;> assumption

private theorem consume_ok {one : Kernel.Proofs.Checked.Ena.Step cfg m → Option (Kernel.Proofs.Checked.Ena.Step cfg m)}
    (h : ControlLog s) (step : ∀ t u, ControlLog t → one t = some u → ControlLog u) (n : Nat) :
    ControlLog (consume one s n) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [consume]
    cases eq : one s with
    | none => exact h
    | some u => exact ih (step s u h eq)

private theorem bind_result {α β : Type} {x : Option α} {f : α → Option β} {t : β}
    (h : (x >>= f) = some t) : ∃ u, f u = some t := by
  cases x with
  | none => contradiction
  | some u => exact ⟨u,h⟩

private theorem fetch (s t : Kernel.Proofs.Checked.Ena.Step cfg m) (h : ControlLog s) (eq : txOne s = some t) :
    ControlLog t := by
  unfold txOne at eq
  obtain ⟨_,eq⟩ := bind_result eq
  obtain ⟨⟨_,_⟩,eq⟩ := bind_result eq
  obtain rfl := Option.some.inj eq
  exact h

private theorem notify (h : ControlLog s) (tx : Bool) (tail : Nat) :
    ControlLog (ioNotify s tx tail) := by
  simp only [ioNotify,Id.run,pure]
  repeat' first
    | with_reducible exact h
    | with_reducible exact (h.queue _ _).ctrl _
    | with_reducible exact h.consume_ok fetch _
    | split

private theorem resets (h : ControlLog s) (v : Nat) : ControlLog (reset s v) := by
  simp only [reset]
  split
  · apply reg
    exact (h.device _).fold (fun _ ht _ => ht.reg _ _)
  · split
    · exact (h.device _).reg _ _
    · exact h

private theorem trigger (h : ControlLog s) (e : MmioWriteEvent) : ControlLog (handle s e) := by
  have armed := h.reg e.offset sentinel.toNat
  simp only [handle]
  repeat' first
    | with_reducible apply branch
    | with_reducible exact armed
    | with_reducible exact armed.resets _
    | with_reducible exact armed.ctrl _
    | with_reducible exact armed.notify _ _
    | split

private theorem words (h : ControlLog s) (a : Nat) (ws : List Nat) :
    ControlLog (putWords s a ws) := by
  unfold putWords
  apply h.fold
  rintro t ht ⟨w,i⟩
  exact ht.field _ _ _ trivial

private theorem cq (h : ControlLog s) (cmd : ByteArray) (out : Nat) :
    ControlLog (createCq s cmd out).1 := by
  simp only [createCq,Id.run,pure,bind]
  repeat' first
    | with_reducible exact h
    | with_reducible apply field
    | with_reducible apply queue
    | with_reducible exact h.ctrl _
    | exact trivial
    | split

private theorem sq (h : ControlLog s) (cmd : ByteArray) (out : Nat) :
    ControlLog (createSq s cmd out).1 := by
  simp only [createSq,Id.run,pure]
  repeat' first
    | with_reducible exact h
    | with_reducible apply field
    | with_reducible apply queue
    | with_reducible exact h.ctrl _
    | exact trivial
    | split

private theorem destroy_sq (h : ControlLog s) (cmd : ByteArray) :
    ControlLog (destroySq s cmd).1 := by
  simp only [destroySq,Id.run,pure]
  repeat' first
    | with_reducible exact h
    | with_reducible apply queue
    | with_reducible exact h.ctrl _
    | split

private theorem destroy_cq (h : ControlLog s) (cmd : ByteArray) :
    ControlLog (destroyCq s cmd).1 := by
  simp only [destroyCq,Id.run,pure]
  repeat' first | exact h | split

private theorem choose {p : Prop} [Decidable p] {x y : Kernel.Proofs.Checked.Ena.Step cfg m × Nat}
    (h : ControlLog x.1) (g : ControlLog y.1) : ControlLog (if p then x else y).1 := by
  split <;> assumption

private theorem command (h : ControlLog s) (cmd : ByteArray) (out : Nat) :
    ControlLog (adminCommand s cmd out).1 := by
  simp only [adminCommand]
  split
  · exact h.sq _ _
  · exact h.destroy_sq _
  · exact h.cq _ _
  · exact h.destroy_cq _
  all_goals
    repeat' first
      | with_reducible apply choose
      | with_reducible exact h
      | with_reducible apply ctrl
      | with_reducible apply words
      | with_reducible apply field
      | with_reducible apply bytes
      | exact trivial
      | split

private theorem one (i : Ena.Input) (aq acq depth cdepth : Nat) (s t : Kernel.Proofs.Checked.Ena.Step cfg m)
    (h : ControlLog s) (eq : adminOne i aq acq depth cdepth s = some t) : ControlLog t := by
  dsimp only [adminOne] at eq
  obtain ⟨_,eq⟩ := bind_result eq
  obtain ⟨cmd,eq⟩ := bind_result eq
  obtain rfl := Option.some.inj eq
  let out := ringEntry acq cdepth 64 s.nic.adminHead
  have first := h.field (out + 4) 60 0 (c := .other) trivial
  have result := choose (p := (i.adminError != 0 || decide (s.nic.adminHead ≥ 11) &&
      (i.badCommandId || i.badAdminFlags || i.badAdminPhase || i.adminExtended.toNat != 0)) = true)
    (x := (putField s (out+4) 60 0,i.adminError.toNat)) first (first.command cmd out)
  apply device
  repeat' first
    | with_reducible exact result
    | with_reducible apply branch
    | with_reducible apply field
    | with_reducible apply ctrl
    | exact trivial

private theorem admin (h : ControlLog s) (i : Ena.Input) (tail : Nat) :
    ControlLog (adminNotify i s tail) := by
  simp only [adminNotify,Id.run,pure]
  repeat' first
    | with_reducible exact h
    | with_reducible exact h.consume_ok (one i _ _ _ _) _
    | split

private theorem read_request (h : ControlLog s) (v : Nat) : ControlLog (readless s v) := by
  simp only [readless]
  split
  · repeat' with_reducible apply field
    all_goals first | exact h | exact trivial
  · exact h

private theorem control (h : ControlLog s) (i : Ena.Input) : ControlLog (serviceControl s i) := by
  unfold serviceControl
  dsimp -zeta only [Id.run]
  extract_lets
  rename_i initial done send offer run old
  have send_ok {t : Kernel.Proofs.Checked.Ena.Step cfg m} (ht : ControlLog t) : ControlLog (send () t) := by
    simp only [send,done,pure]
    split
    · apply branch
      · apply ctrl
        exact ((ht.bytes _ _ trivial).bytes _ _ trivial).field _ _ _ trivial
      · exact ht
    · exact ht
  have offer_ok {t : Kernel.Proofs.Checked.Ena.Step cfg m} (ht : ControlLog t) : ControlLog (offer () t) := by
    simp only [offer]
    split
    · rename_i event _
      apply branch
      · apply branch
        · exact send_ok (ht.ctrl {t.nic.ctrl with
            pendingEvents := t.nic.ctrl.pendingEvents ++ [event.data]})
        · exact send_ok ht
      · exact send_ok ht
    · exact send_ok ht
  have run_ok {t : Kernel.Proofs.Checked.Ena.Step cfg m} (ht : ControlLog t) : ControlLog (run () t) := by
    simp only [run]
    split
    · exact branch (offer_ok ((ht.ctrl _).admin _ _)) (offer_ok ht)
    · exact offer_ok ht
  simp only [old,initial]
  split
  · exact branch (run_ok ((h.ctrl _).read_request _)) (run_ok h)
  · exact run_ok h

private theorem pending (h : ControlLog s) (i : Ena.Input) : ControlLog (finishRx s i) := by
  simp only [finishRx,writeRxCq]
  split
  · split
    · apply queue
      repeat' with_reducible apply field
      all_goals first | exact h | exact trivial
    · exact h
  · exact h

private theorem transmit (h : ControlLog s) (ready : Bool) :
    ControlLog (Kernel.Proofs.Checked.Ena.completeTx s ready) := by
  simp only [Kernel.Proofs.Checked.Ena.completeTx]
  split
  · exact h
  · split
    · apply ctrl
      apply byte
      repeat' with_reducible apply field
      all_goals first | exact h | exact trivial
    · exact h

private theorem tx (h : ControlLog s) (i : Ena.Input) : ControlLog (serviceTx s i) := by
  simp only [serviceTx]
  apply transmit
  split
  · exact h
  · exact branch ((h.ctrl _).notify _ _) h

private theorem service (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input) :
    ControlLog (applyBar0Writes cfg d m i) := by
  have start : ControlLog (beginStep cfg d m) := by
    intro w hw
    contradiction
  have triggers := start.fold (xs := barEvents cfg m) (f := handle) (fun _ ht e => ht.trigger e)
  have done := (triggers.control i).pending i
  have prepared : ControlLog (prepareService cfg d m i (barEvents cfg m)) :=
    done.fold fun _ ht _ => branch ht (ht.reg _ _)
  exact prepared.tx i

end ControlLog

theorem io_no_buffer {d : Ena.Device} {i : Ena.Input} {wr : DmaWrite}
    (hit : wr ∈ (applyBar0Writes cfg d m i).journal) {pos id : Nat} :
    ¬ (wr.cause = .payload pos id ∨ wr.cause = .bufferOnly pos id) := by
  have ok := ControlLog.service cfg d m i wr (List.mem_reverse.mp hit)
  rintro (eq | eq) <;> rw [eq] at ok <;> exact ok

theorem io_no_payload {d : Ena.Device} {i : Ena.Input} {pos id : Nat} {a : Addr} {v : UInt8} :
    (⟨.payload pos id,a,v⟩ : DmaWrite) ∉ (applyBar0Writes cfg d m i).journal :=
  fun hit => io_no_buffer (pos := pos) (id := id) hit (.inl rfl)

end Kernel.Proofs.Direct.RxPair
