import Kernel.Proofs.RunServiceRing

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

openEnaInternals

variable {h i id : Nat} {live : List RxCompletion} {m n : Ram}
  {d x : Ena.Device} {c : RxCompletion} {P : History}

theorem separate_ids {xs ys : List Nat} (unique : (xs ++ ys).Nodup) (hx : id ∈ xs) :
    id ∉ ys := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.cons_append,List.nodup_cons] at unique
    rcases List.mem_cons.mp hx with rfl | old
    · exact fun hy => unique.1 (List.mem_append.mpr (.inr hy))
    · exact ih unique.2 old

theorem erase_perm {α : Type} {xs : List α} {a : α} (hit : xs[i]? = some a) :
    (a :: xs.eraseIdx i).Perm xs := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons b xs ih =>
    cases i with
    | zero =>
      have eq : b = a := Option.some.inj hit
      subst a
      exact List.Perm.refl _
    | succ j =>
      have rest := ih (i := j) (show xs[j]? = some a from hit)
      exact (List.Perm.swap b a _).trans (rest.cons b)

theorem outside_buffers {p : Nat} {a : Addr} (ha : RxPost.Buffer id a) :
    ¬ Entry p a := by
  change id < 32 ∧ bufBase id ≤ a.toNat ∧ a.toNat < bufBase id + 2048 at ha
  unfold Entry cqBase
  unfold bufBase at ha
  omega

theorem outside_entry {p : Nat} {a : Addr} (ha : Entry p a) : ¬ RxPost.Buffer id a :=
  fun buf => outside_buffers buf ha

def reserve (d : Ena.Device) (i : Nat) (c : RxCompletion) : Ena.Device :=
  let ctrl := {d.ctrl with rxPool := d.ctrl.rxPool.eraseIdx i}
  if d.ctrl.pendingRx.isSome then
    {d with ctrl := {ctrl with rxBacklog := ctrl.rxBacklog ++ [c]}}
  else {d with ctrl := {ctrl with pendingRx := some c}}

theorem reserve_waiting (well : d.ctrl.pendingRx = none → d.ctrl.rxBacklog = [])
    (i : Nat) (c : RxCompletion) : waiting (reserve d i c) = waiting d ++ [c] := by
  cases eq : d.ctrl.pendingRx with
  | some x => simp [waiting,reserve,eq]
  | none => simp [waiting,reserve,eq,well eq]

theorem reserve_pool (d : Ena.Device) (i : Nat) (c : RxCompletion) :
    (reserve d i c).ctrl.rxPool = d.ctrl.rxPool.eraseIdx i := by
  unfold reserve
  split <;> rfl

theorem reserve_rx (d : Ena.Device) (i : Nat) (c : RxCompletion) :
    (reserve d i c).rx = d.rx := by
  unfold reserve
  split <;> rfl

theorem reserve_pending (d : Ena.Device) (i : Nat) (c : RxCompletion) :
    (reserve d i c).ctrl.pendingRx ≠ none := by
  cases eq : d.ctrl.pendingRx <;> simp [reserve,eq]

namespace Ring

theorem disjoint (inv : Ring P h live d m) (used : c ∈ live ++ waiting d) :
    c.id ∉ poolIds d :=
  separate_ids inv.ids (List.mem_map.mpr ⟨c,used,rfl⟩)

theorem no_reuse (inv : Ring P h live d m) (used : c ∈ live ++ waiting d) :
    d.rxPoolHasId c.id = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨entry,mem,eq⟩ := List.any_eq_true.mp hit
  exact inv.disjoint used (List.mem_map.mpr ⟨entry,mem,beq_iff_eq.mp eq⟩)

theorem scratch (inv : Ring P h live d m) (free : id ∈ poolIds d)
    (mem : Frame (fun a => ¬ RxPost.Buffer id a) m n) : Ring P h live d n := by
  apply inv.keep (fun _ => mem.mono (fun _ ha => outside_entry ha))
  intro c hc
  refine mem.mono ?_
  intro a buf clash
  have eq := buf.index.trans clash.index.symm
  exact inv.disjoint hc (eq.symm ▸ free)

theorem acquire (inv : Ring P h live d m) {post : Nat × Array UInt8}
    (hit : d.ctrl.rxPool[i]? = some post) (rank : c.producer = frontier d)
    (name : poolId post = c.id) (room : c.producer < h + 32) (packet : Packet P m c) :
    Ring P h live (reserve d i c) m := by
  have slots : live ++ waiting (reserve d i c) = (live ++ waiting d) ++ [c] := by
    rw [reserve_waiting inv.canonical,List.append_assoc]
  have cnt := inv.count
  refine ⟨(reserve_rx _ _ _).trans inv.queue,?_,fun he => False.elim (reserve_pending _ _ _ he),
    ?_,?_,?_,?_,inv.entries,inv.empty⟩
  · rw [reserve_pool]; exact inv.wires.eraseIdx _
  · rw [slots,List.length_append,List.length_singleton]
    omega
  · rw [slots]
    exact inv.ranks.append (rank.trans cnt)
  · have perm := (erase_perm hit).map poolId
    rw [List.map_cons,name] at perm
    rw [slots,poolIds,reserve_pool,List.map_append,List.append_assoc,List.map_cons,List.map_nil,
      List.singleton_append]
    exact (List.Perm.append_left _ perm).nodup_iff.mpr inv.ids
  · rw [slots]
    intro z hz
    rcases List.mem_append.mp hz with old | fresh
    · exact inv.packets _ old
    · obtain rfl := List.mem_singleton.mp fresh
      exact packet

theorem publish (inv : Ring P h live d m) (pending : d.ctrl.pendingRx = some c)
    (rank : c.producer = h + live.length) :
    Ring P h (live ++ [c]) (RunService.publish d (queueState h live.length))
      (cqRam m (h + live.length) c) := by
  let q := queueState h live.length
  have slots : (live ++ [c]) ++ waiting (RunService.publish d q) = live ++ waiting d := by
    rw [waiting_publish,List.append_assoc,waiting,pending]
    rfl
  have count : h + (live ++ [c]).length = h + live.length + 1 := by simp [Nat.add_assoc]
  refine ⟨?_,inv.wires,?_,?_,?_,?_,?_,?_,?_⟩
  · change some {q with head := q.head+1} = _
    simp only [q,queueState,count]
  · change d.ctrl.rxBacklog.head? = none → d.ctrl.rxBacklog.drop 1 = []
    cases d.ctrl.rxBacklog <;> simp
  · rw [slots]
    exact inv.room
  · rw [slots]; exact inv.ranks
  · rw [slots]; exact inv.ids
  · rw [slots]
    exact fun z hz => (inv.packets z hz).frame
      ((cq_outside _ _ _).mono (fun _ buf => outside_buffers buf))
  · intro z hz
    rcases List.mem_append.mp hz with old | fresh
    · obtain ⟨lo,hi⟩ := inv.ranks.bounds old
      have limit := inv.room
      rw [List.length_append] at limit
      exact (inv.entries z old).frame ((cq_outside _ _ _).mono
        (fun _ loc => distinct hi (by omega) loc))
    · obtain rfl := List.mem_singleton.mp fresh
      rw [rank]
      exact descriptor _ _ _
  · rw [count]
    exact inv.empty.advance c

end Ring

end Kernel.Proofs.Direct.RunService
