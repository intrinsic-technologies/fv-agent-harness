import Harness.Proofs.ServiceHistoryFrame

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}

def Below (s : X86.State σ) (n j : Nat) :=
  (stackPtr s).toNat - n ≤ j ∧ j < (stackPtr s).toNat

structure Buffer (m : σ) (x : Word) (xs : Bytes) : Prop where
  range : Readable x xs.length
  data : Resident m x xs

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Buffer.limit (h : Buffer m x xs) : x.toNat + xs.length ≤ 0x103ff0000 := by
  have ok := h.range
  unfold Readable Writable at ok; omega

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Buffer.take (h : Buffer m x xs) (n : Nat) : Buffer m x (xs.take n) := by
  refine ⟨?_,h.data.take n⟩
  have ok := h.range
  unfold Readable Writable at *
  rw [List.length_take]; omega

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Buffer.tail (h : Buffer m x (xs ++ ys)) : Buffer m (bump x xs.length) ys :=
  ⟨h.range.part (by rw [List.length_append]; exact Nat.le_refl _),h.data.tail⟩

theorem Buffer.move (h : Buffer m x xs) (d : Delta m m' P)
    (off : ∀ j, x.toNat ≤ j → j < x.toNat + xs.length → ¬P j) : Buffer m' x xs :=
  ⟨h.range,d.bytes h.data (by have := h.limit; omega) off⟩

structure CallResult (c : Region) (s t : X86.State σ) (pc : Nat) (P : Nat → Prop) : Prop
    extends Binary.Site c t pc where
  path : Walk s t
  delta : Delta s.external t.external P
  sp : stackPtr t = stackPtr s
  saved : ∀ r ∈ preserved, gpr t r = gpr s r

variable [Separate σ]

theorem callDelta (w : Pushed s t i x) (room : Space s n) (le : 8 ≤ n) :
    Delta s.external t.external (Below s 8) := by
  have pos := room.push le
  unfold Space at room
  rw [w.mem]
  exact (storeDelta _ t x (x := pushAddr s) (.inr (by omega))).widen
    (by unfold Span Below; intros; omega)

theorem callStart (w : Pushed s t i (pcAt j)) (room : Space s 136) (l : Layout s.external)
    (target : (pcAt j).toNat < memoryLimit σ) : Start t := by
  have pos := room.push (by decide)
  refine ⟨?_,(callDelta w room (by decide)).live l,?_⟩
  · unfold Space at *; rw [w.sp]; omega
  · change (memLoad t.external (stackPtr t) 64).toNat < _
    rw [w.sp,w.slot]; exact target

theorem compareCall [StackModel σ] (w : Pushed s t 0x9e (pcAt j)) (pin : c.found image)
    (wide : 0x100100000 ≤ memoryLimit σ) (target : (pcAt j).toNat < memoryLimit σ)
    (l : Layout s.external) (room : Space s 16)
    (left : Buffer s.external (gpr s 7) xs) (right : Buffer s.external (gpr s 6) ys)
    (a : ∀ k, (gpr s 7).toNat ≤ k → k < (gpr s 7).toNat + xs.length → ¬ Below s 16 k)
    (b : ∀ k, (gpr s 6).toNat ≤ k → k < (gpr s 6).toNat + ys.length → ¬ Below s 16 k)
    (count : gpr s 2 = word xs.length) (len : xs.length = ys.length) :
    ∃ u, CallResult c s u j (Below s 16) ∧ (dword u 0 = 0 ↔ xs = ys) := by
  have pos := room.push (by decide)
  have rt : Space t 8 := by unfold Space at *; rw [w.sp]; omega
  have nt := rt.push (by decide)
  have call := callDelta w room (by decide)
  have lt' := call.live l
  have top : stackTop t = pcAt j := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [w.sp,w.slot]
  have layout := lt'.lib rt (by rw [top]; exact target) Ulib.memcmpFound
  have dt : Delta s.external (libSpill t) (Below s 16) := by
    unfold Space at room rt
    rw [w.sp] at nt
    exact (call.widen (by unfold Below; intros; omega)).trans
      ((storeDelta _ t (gpr t 5) (x := pushAddr t) (.inr (by omega))).widen
        (by unfold Span Below; intros; omega))
  have src : ∀ u : X86.State σ, u.external = libSpill t →
      ByteSource u (gpr t 7) xs ∧ ByteSource u (gpr t 6) ys := by
    intro u eq
    have d : Delta s.external u.external (Below s 16) := eq.symm ▸ dt
    have live := d.live l
    rw [w.keep 7 (by decide),w.keep 6 (by decide)]
    exact ⟨live.source (left.move d a).data left.range,live.source (right.move d b).data right.range⟩
  obtain ⟨u,r,ret,ok⟩ := Ulib.memcmp_ret ⟨w.ready,w.rip,wide,lt'.code Ulib.memcmpFound⟩
    layout src ((w.keep 2 (by decide)).trans count) (by have := left.limit; omega) len
  have delta : Delta s.external u.external (Below s 16) := ret.mem.symm ▸ dt
  refine ⟨u,⟨⟨ret.ready,ret.rip.trans top,wide,(delta.live l).code pin⟩,
    (walk_one w.step).join ret.path.path,delta,?_,?_⟩,?_⟩
  · rw [ret.sp,w.sp,pushAddr,BitVec.sub_add_cancel]
  · intro d hd
    have ns := (show ∀ e ∈ preserved, e ≠ 4 by decide) d hd
    rw [ret.saved d hd,w.keep d (by simpa using ns)]
  · rw [dword,ret.value,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
    exact ok

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
