import Harness.Proofs.ServiceHistoryLocal
import Harness.Proofs.ServiceDecodeFunction

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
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
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

variable {raw : Bytes} {fn : Decoder} {pair : Bytes × Bytes}

theorem change (d : ∀ x : Word, ¬ P x.toNat → PhysicalMemory.read m' x = PhysicalMemory.read m x)
    (rights : ∀ {ty a n}, DataModel.Accessible ty m a n → DataModel.Accessible ty m' a n)
    (off : ∀ j, P j → 0x100166694 ≤ j) (s : X86.State σ) (e : s.external = m') :
    Binary.Change {s with external := m} s 0x100166694 (2^64) := by
  refine ⟨by rw [e]; exact fun h => rights h,?_⟩
  intro x bound
  rw [e]
  have := x.isLt
  exact d x (fun f => by have := off _ f; omega)

variable [Separate σ]

theorem toDecoder (d : Delta m m' P) (off : ∀ j, P j → 0x100166694 ≤ j) :
    Decode.Changed m m' P := by
  refine ⟨d.keep,fun l => ⟨?_,?_,?_⟩,fun h => d.rights h⟩
  · intro s e
    exact (change d.keep d.rights off s e).mapped (l.text _ rfl)
      (by rw [ServiceElf.address,ServiceElf.width]; decide) (by decide)
  · intro s e x n ok
    exact (change d.keep d.rights off s e).read (l.readable _ rfl x n ok)
  intro s e x n ok
  exact (change d.keep d.rights off s e).write (l.writable _ rfl x n ok)

theorem fromDecoder (d : Decode.Changed m m' P) (off : ∀ j, P j → 0x100166694 ≤ j) :
    Delta m m' P := by
  refine ⟨d.keep,fun l => ⟨?_,?_,?_,fun _ _ ok => d.rights (l.rmw _ _ ok)⟩,fun h => d.rights h⟩
  · intro s e
    exact (change d.keep d.rights off s e).mapped (l.text _ rfl)
      (by rw [ServiceElf.address,ServiceElf.width]; decide) (by decide)
  · intro s e x n ok
    exact (change d.keep d.rights off s e).read (l.input _ rfl x n ok)
  intro s e x n ok
  exact (change d.keep d.rights off s e).write (l.output _ rfl x n ok)

theorem loaded (h : Work .receive code s t pc) (l : Decode.Loaded s.external) :
    Decode.Loaded t.external :=
  (toDecoder h.delta (fun _ f => (Footprint.disjoint h.space f).2.2.2)).live l

omit [Separate σ] in
theorem decoderConstants (ro : Constants m) (l : Layout m) : Decode.Constants m :=
  ⟨ro,fun s e x n lo hi => l.input s e x n (.inr (.inl ⟨lo,hi⟩))⟩

omit [Separate σ] in
theorem decoderBack {dest : Nat} (h : Guarded .receive code s t pc)
    (w : Pushed t a dest (pcAt j)) (ret : Decode.Back a u u.external x)
    (d : Delta t.external u.external P) : CallResult code t u j P := by
  refine ⟨⟨ret.ready,?_,h.wide,(d.live h.saved.live).code h.pin⟩,
    (walk_one w.step).join ret.path,d,?_,?_⟩
  · rw [ret.rip]; change memLoad a.external (stackPtr a) 64 = _; rw [w.sp,w.slot]
  · rw [ret.sp,w.sp,pushAddr,BitVec.sub_add_cancel]
  intro i hi
  have ns := (show ∀ e ∈ preserved, e ≠ 4 by decide) i hi
  rw [ret.saved i hi,w.keep i (by simpa using ns)]

omit [Separate σ] in
theorem below (h : Work .receive code s t pc) :
    (stackPtr t).toNat = (stackPtr s).toNat - 104 := h.region

omit [Separate σ] in
theorem depth (h : Work .receive code s t pc) : Space s 2304 := h.space

theorem decoderPush {dest : Nat} (h : Guarded .receive code s t pc)
    (w : Pushed t a dest (pcAt j)) (l : Decode.Loaded s.external)
    (target : (pcAt j).toNat < 0x100100000 := by decide) :
    Decode.Loaded a.external ∧ Decode.FrameRoom a ∧ 0x103ef1800 ≤ (stackPtr a).toNat ∧
      (stackTop a).toNat < memoryLimit σ ∧ Delta t.external a.external (Below t 8) := by
  have sp := depth h.toWork
  have region := below h.toWork
  have loc := h.room.push (by decide)
  have call := callDelta w h.room (by decide)
  unfold Space at sp
  refine ⟨(toDecoder call (by unfold Below; intros; omega)).live (loaded h.toWork l),
    ?_,?_,?_,call⟩
  · unfold Decode.FrameRoom; rw [w.sp]; omega
  · rw [w.sp]; omega
  change (memLoad a.external (stackPtr a) 64).toNat < _
  rw [w.sp,w.slot]; exact h.limit j target

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
