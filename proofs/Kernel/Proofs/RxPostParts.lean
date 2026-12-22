import Kernel.Proofs.RxPostJournal

namespace Kernel.Proofs.Direct.RxPost
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}
  {P : Prop} {i : Ena.Input} {f : ByteArray} {first : Nat} {part : RxPart}
  {parts : List RxPart} {delay : Bool}

namespace Seen

theorem scratch (h : Seen d P s) (w : RxWrite) : Seen d P (writeRxBuffer s w) := by
  simp only [writeRxBuffer,Id.run,pure]
  split
  · exact h
  · split
    · rename_i q hq
      split
      · rename_i p hp
        split
        · exact h
        · rename_i bound
          obtain ⟨present,_,loc⟩ := h.pool.lookup hq hp
          refine (h.bytes _ _ _ ?_).2
          intro j hj
          refine ⟨.scratch present,?_⟩
          intro targets
          obtain ⟨_,_,pub,addr,len⟩ := loc targets
          rw [addr,Nat.add_assoc _ w.offset j]
          rw [len] at bound
          exact .scratch pub (by omega)
      · exact h
    · exact h

theorem scratches (h : Seen d P s) (ws : List RxWrite) :
    Seen d P (ws.foldl writeRxBuffer s) :=
  List.foldlRecOn (motive := Seen d P) ws writeRxBuffer h (fun _ hs w _ => hs.scratch w)

private theorem backlog (h : Seen d P s) (c : RxCompletion) :
    Seen d P (withCtrl s {s.nic.ctrl with rxBacklog := s.nic.ctrl.rxBacklog ++ [c]}) := by
  apply h.control
  · exact fun _ h' => h'
  intro x hx
  dsimp only
  rw [List.mem_append] at hx ⊢
  exact hx.imp_right (fun hk => List.mem_append.mpr (.inl hk))

private theorem defer (h : Seen d P s) (c : RxCompletion)
    (none : ¬ s.nic.ctrl.pendingRx.isSome = true) :
    Seen d P (withCtrl s {s.nic.ctrl with pendingRx := some c}) := by
  apply h.control
  · exact fun _ h' => h'
  intro x hx
  cases hp : s.nic.ctrl.pendingRx with
  | none =>
    simp only [hp,Option.toList_none,List.nil_append] at hx
    exact List.mem_append.mpr (.inr hx)
  | some => simp [hp] at none

theorem fragment (h : Seen d P s) (ok : P)
    (run : receivePart s f first part delay = some t) : Seen d P t := by
  dsimp only [receivePart] at run
  obtain ⟨q,hq,rest⟩ := selected run
  obtain ⟨p,hp,checks⟩ := selected rest
  obtain ⟨bound,free⟩ := passed checks
  obtain ⟨_,result⟩ := passed free
  obtain ⟨present,post,loc⟩ := h.pool.lookup hq hp
  have out := h.bytes (RxPost.addr p + part.metadata.offset.toNat)
      (f.extract first (first + part.len)) (.payload (RxPost.position p) (RxPost.id p)) (by
    intro j hj
    refine ⟨.payload present ok,?_⟩
    intro targets
    obtain ⟨_,_,pub,addr,len⟩ := loc targets
    rw [len] at bound
    rw [addr,Nat.add_assoc _ part.metadata.offset.toNat j]
    simp only [ByteArray.size_extract] at hj
    simp only [Bool.and_eq_true,decide_eq_true_eq] at bound
    exact .payload pub (by omega) ok)
  let ctrl := {s.nic.ctrl with rxPool := s.nic.ctrl.rxPool.eraseIdx (RxPost.index p)}
  have erase := out.2.control ctrl (by rw [out.1]; exact List.eraseIdx_subset)
    (by rw [out.1]; exact fun _ he => he)
  split at result
  · obtain rfl := Option.some.inj result
    exact erase
  · split at result
    · obtain rfl := Option.some.inj result
      exact erase.backlog _
    · rename_i empty
      split at result
      · obtain rfl := Option.some.inj result
        exact erase.defer _ empty
      · obtain rfl := Option.some.inj result
        refine erase.completion q _ ((congrArg Ena.Device.rx out.1).trans hq) post ?_ ok
        intro targets
        obtain ⟨base,depth,pub,_⟩ := loc targets
        exact ⟨base,depth,pub⟩

private theorem traverse {α : Type} {R : α → Prop}
    {next : RxPart → α → Option (ForInStep α)} {u v : α} {xs : List RxPart}
    (init : R u) (run : forIn xs u next = some v)
    (advance : ∀ a y z, R y → next a y = some z → ∃ w, z = .yield w ∧ R w) :
    R v := by
  induction xs generalizing u with
  | nil =>
    obtain rfl := Option.some.inj run
    exact init
  | cons a xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨z,hz,rest⟩ := selected run
    obtain ⟨w,rfl,hw⟩ := advance a u z init hz
    exact ih hw rest

theorem fragments (h : Seen d P s) (ok : P)
    (run : receiveParts s f parts delay = some t) : Seen d P t := by
  dsimp only [receiveParts] at run
  obtain ⟨_,rest⟩ := passed run
  obtain ⟨⟨u,j⟩,loop,finish⟩ := selected rest
  obtain ⟨_,result⟩ := passed finish
  obtain rfl := Option.some.inj result
  apply traverse (R := fun y : Kernel.Proofs.Checked.Ena.Step cfg m × Nat => Seen d P y.1) h loop
  rintro a ⟨v,n⟩ z prev hz
  dsimp only at hz
  obtain ⟨_,read⟩ := passed hz
  obtain ⟨w,hw,out⟩ := selected read
  obtain rfl := Option.some.inj out
  exact ⟨_,rfl,prev.fragment ok hw⟩

theorem arrival (h : Seen d False s) (run : receive i s f = some t) :
    Seen d (t.rxFrames = [f]) t := by
  dsimp only [receive] at run
  obtain ⟨_,act⟩ := passed run
  have pre : Seen d True s := h.map False.elim
  split at act
  · obtain rfl := Option.some.inj act
    exact h.map False.elim
  · obtain ⟨_,out⟩ := passed act
    obtain rfl := Option.some.inj out
    exact (h.scratch _).map False.elim
  · obtain ⟨u,part,out⟩ := selected act
    obtain rfl := Option.some.inj out
    have post := pre.fragment trivial part
    exact ⟨post.pool,fun w hw => (post.log w hw).map (fun _ => rfl)⟩
  · obtain ⟨u,parts,out⟩ := selected act
    obtain rfl := Option.some.inj out
    have post := pre.fragments trivial parts
    exact ⟨post.pool,fun w hw => (post.log w hw).map (fun _ => rfl)⟩

end Seen

theorem async_seen (cfg : Ena.Config) (d : Ena.Device) (m : Ram)
    (frame : Option ByteArray) (i : Ena.Input) :
    let out := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i
    Seen d (∃ f, frame = some f ∧ out.rxFrames = [f]) out := by
  have scratch : Seen d False (i.rxWrites.foldl writeRxBuffer (start cfg d m)) :=
    Seen.init.scratches _
  unfold Kernel.Proofs.Checked.Ena.deliverAsyncRx
  cases frame with
  | none => exact scratch.map False.elim
  | some f =>
    dsimp only
    cases hr : receive i (i.rxWrites.foldl writeRxBuffer (start cfg d m)) f with
    | none => exact scratch.map False.elim
    | some t => exact (scratch.arrival hr).map (fun eq => ⟨f,rfl,eq⟩)

theorem Programmed.async (h : Programmed d) (cfg : Ena.Config) (m : Ram)
    (frame : Option ByteArray) (i : Ena.Input) :
    Programmed (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i).nic :=
  h.ofPool (async_seen cfg d m frame i).pool

end Kernel.Proofs.Direct.RxPost
