import Kernel.Proofs.EgressRunTx

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}

private def NoFrames (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop := s.txFrames = []

namespace NoFrames

private theorem fold {α : Type} (h : NoFrames s) {xs : List α}
    {f : Kernel.Proofs.Checked.Ena.Step cfg m → α → Kernel.Proofs.Checked.Ena.Step cfg m}
    (step : ∀ t, NoFrames t → ∀ a, NoFrames (f t a)) : NoFrames (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons a xs ih => exact ih (step s h a)

private theorem field (h : NoFrames s) (a len v : Nat) {c : DmaCause} :
    NoFrames (putField s a len v c) := (field_frames s a len v c).trans h

private theorem bytes (h : NoFrames s) (a : Nat) (data : ByteArray) {c : DmaCause} :
    NoFrames (putBytes s a data c) := by
  unfold putBytes
  apply h.fold
  intro t ht i
  dsimp only [putByte]
  split <;> exact ht

private theorem reg (h : NoFrames s) (a v : Nat) : NoFrames (setReg s a v) :=
  h.field _ _ _

private theorem ctrl (h : NoFrames s) (u : ControllerState) : NoFrames (withCtrl s u) := h

private theorem queue (h : NoFrames s) (tx : Bool) (q : IoQueue) :
    NoFrames (withQueue s tx q) := h

private theorem device (h : NoFrames s) (d : Ena.Device) :
    NoFrames {s with nic := d} := h

private theorem branch {p : Prop} [Decidable p] {t : Kernel.Proofs.Checked.Ena.Step cfg m}
    (h : NoFrames s) (g : NoFrames t) : NoFrames (if p then s else t) := by
  split <;> assumption

private theorem consume_ok {one : Kernel.Proofs.Checked.Ena.Step cfg m → Option (Kernel.Proofs.Checked.Ena.Step cfg m)}
    (h : NoFrames s) (step : ∀ t u, NoFrames t → one t = some u → NoFrames u) (n : Nat) :
    NoFrames (consume one s n) := by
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

private theorem notify (h : NoFrames s) (tail : Nat) :
    NoFrames (ioNotify s false tail) := by
  simp only [ioNotify, Id.run, pure, Bool.false_eq_true, ite_false]
  repeat' first
    | with_reducible exact h
    | with_reducible exact (h.queue _ _).ctrl _
    | split

private theorem resets (h : NoFrames s) (v : Nat) : NoFrames (reset s v) := by
  simp only [reset]
  split
  · apply reg
    exact (h.device _).fold (fun _ ht _ => ht.reg _ _)
  · split
    · exact (h.device _).reg _ _
    · exact h

private theorem trigger (h : NoFrames s) (e : MmioWriteEvent) : NoFrames (handle s e) := by
  have armed := h.reg e.offset sentinel.toNat
  simp only [handle]
  repeat' first
    | with_reducible apply branch
    | with_reducible exact armed
    | with_reducible exact armed.resets _
    | with_reducible exact armed.ctrl _
    | with_reducible exact armed.notify _
    | split

private theorem words (h : NoFrames s) (a : Nat) (ws : List Nat) :
    NoFrames (putWords s a ws) := by
  unfold putWords
  apply h.fold
  rintro t ht ⟨w,i⟩
  exact ht.field _ _ _

private theorem cq (h : NoFrames s) (cmd : ByteArray) (out : Nat) :
    NoFrames (createCq s cmd out).1 := by
  simp only [createCq,Id.run,pure,bind]
  repeat' first
    | with_reducible exact h
    | with_reducible apply field
    | with_reducible apply queue
    | with_reducible exact h.ctrl _
    | split

private theorem sq (h : NoFrames s) (cmd : ByteArray) (out : Nat) :
    NoFrames (createSq s cmd out).1 := by
  simp only [createSq,Id.run,pure]
  repeat' first
    | with_reducible exact h
    | with_reducible apply field
    | with_reducible apply queue
    | with_reducible exact h.ctrl _
    | split

private theorem destroy_sq (h : NoFrames s) (cmd : ByteArray) :
    NoFrames (destroySq s cmd).1 := by
  simp only [destroySq,Id.run,pure]
  repeat' first
    | with_reducible exact h
    | with_reducible apply queue
    | with_reducible exact h.ctrl _
    | split

private theorem destroy_cq (h : NoFrames s) (cmd : ByteArray) :
    NoFrames (destroyCq s cmd).1 := by
  simp only [destroyCq,Id.run,pure]
  repeat' first | exact h | split

private theorem choose {p : Prop} [Decidable p] {x y : Kernel.Proofs.Checked.Ena.Step cfg m × Nat}
    (h : NoFrames x.1) (g : NoFrames y.1) : NoFrames (if p then x else y).1 := by
  split <;> assumption

private theorem command (h : NoFrames s) (cmd : ByteArray) (out : Nat) :
    NoFrames (adminCommand s cmd out).1 := by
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
      | split

private theorem one (i : Ena.Input) (aq acq depth cdepth : Nat) (s t : Kernel.Proofs.Checked.Ena.Step cfg m)
    (h : NoFrames s) (eq : adminOne i aq acq depth cdepth s = some t) : NoFrames t := by
  dsimp only [adminOne] at eq
  obtain ⟨_,eq⟩ := bind_result eq
  obtain ⟨cmd,eq⟩ := bind_result eq
  obtain rfl := Option.some.inj eq
  let out := ringEntry acq cdepth 64 s.nic.adminHead
  have first := h.field (out + 4) 60 0 (c := .other)
  have result := choose (p := (i.adminError != 0 || decide (s.nic.adminHead ≥ 11) &&
      (i.badCommandId || i.badAdminFlags || i.badAdminPhase || i.adminExtended.toNat != 0)) = true)
    (x := (putField s (out+4) 60 0,i.adminError.toNat)) first (first.command cmd out)
  apply device
  repeat' first
    | with_reducible exact result
    | with_reducible apply branch
    | with_reducible apply field
    | with_reducible apply ctrl

private theorem admin (h : NoFrames s) (i : Ena.Input) (tail : Nat) :
    NoFrames (adminNotify i s tail) := by
  simp only [adminNotify,Id.run,pure]
  repeat' first
    | with_reducible exact h
    | with_reducible exact h.consume_ok (one i _ _ _ _) _
    | split

private theorem read_request (h : NoFrames s) (v : Nat) : NoFrames (readless s v) := by
  simp only [readless]
  split
  · repeat' with_reducible apply field
    all_goals exact h
  · exact h

private theorem control (h : NoFrames s) (i : Ena.Input) : NoFrames (serviceControl s i) := by
  unfold serviceControl
  dsimp -zeta only [Id.run]
  extract_lets
  rename_i initial done send offer run old
  have send_ok {t : Kernel.Proofs.Checked.Ena.Step cfg m} (ht : NoFrames t) : NoFrames (send () t) := by
    simp only [send,done,pure]
    split
    · apply branch
      · apply ctrl
        exact ((ht.bytes _ _).bytes _ _).field _ _ _
      · exact ht
    · exact ht
  have offer_ok {t : Kernel.Proofs.Checked.Ena.Step cfg m} (ht : NoFrames t) : NoFrames (offer () t) := by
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
  have run_ok {t : Kernel.Proofs.Checked.Ena.Step cfg m} (ht : NoFrames t) : NoFrames (run () t) := by
    simp only [run]
    split
    · exact branch (offer_ok ((ht.ctrl _).admin _ _)) (offer_ok ht)
    · exact offer_ok ht
  simp only [old,initial]
  split
  · exact branch (run_ok ((h.ctrl _).read_request _)) (run_ok h)
  · exact run_ok h

private theorem pending (h : NoFrames s) (i : Ena.Input) : NoFrames (finishRx s i) := by
  simp only [finishRx,writeRxCq]
  split
  · split
    · apply queue
      repeat' with_reducible apply field
      all_goals exact h
    · exact h
  · exact h

end NoFrames

theorem prepare_frames (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input)
    (events : List MmioWriteEvent) : (prepareService cfg d m i events).txFrames = [] := by
  have start : NoFrames (beginStep cfg d m) := rfl
  have triggers := start.fold (xs := events) (f := handle) (fun _ ht e => ht.trigger e)
  have done := (triggers.control i).pending i
  change NoFrames (prepareService cfg d m i events)
  exact done.fold fun _ ht _ => NoFrames.branch ht (ht.reg _ _)

end Kernel.Proofs.Direct.EgressRun
