import Harness.Proofs.ServiceHistoryReturn
import Harness.Proofs.ServiceHistoryText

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
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
variable {lib : Region} {dest : Nat}

structure Static (m : σ) (ptr : Word) (bs : Bytes) : Prop extends Buffer m ptr bs where
  low : ptr.toNat + bs.length ≤ 0x1013e7db0

theorem Static.move (src : Static m x bs) (d : Delta m m' P)
    (off : Free P x.toNat (x.toNat + bs.length)) : Static m' x bs :=
  ⟨src.toBuffer.move d off,src.low⟩

theorem Static.below (src : Static m x bs) (d : Delta m m' (Below s n)) (room : Space s n) :
    Static m' x bs := by
  have := src.low
  unfold Space at room
  exact src.move d (by unfold Free Below; intros; omega)

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Constants.static (ro : Constants m) (pin : RoSlice n bs) : Static m (pcAt n) bs := by
  have pos : (pcAt n).toNat = 0x100000000 + n :=
    addr entry n (by have := pin.2.1; change 0x100000000 + n < 2^64; omega)
  exact ⟨ro.buffer pin,by have := pin.2.1; omega⟩

theorem Guarded.free (h : Guarded r c s t pc) (n : Nat) (lt : n ≤ 200 := by decide) :
    Space t n := by have := h.room; unfold Space at *; omega

theorem Guarded.limit (h : Guarded r c s t pc) (j : Nat) (lt : (pcAt j).toNat < 0x100100000) :
    (pcAt j).toNat < memoryLimit σ := Nat.lt_of_lt_of_le lt h.wide

variable [Separate σ] [StackModel σ]

structure Leaf (s t : X86.State σ) (dest j : Nat) (lib : Region) : Prop where
  pushed : Pushed s t dest (pcAt j)
  site : Binary.Site lib t dest
  layout : ToolsArgs.LibLayout lib t
  top : stackTop t = pcAt j
  space : Space t 8
  live : Layout t.external
  call : Delta s.external t.external (Below s 8)
  spill : Delta s.external (libSpill t) (Below s 16)

omit [Separate σ] [StackModel σ] in
theorem Leaf.back (l : Leaf t a dest j lib) (h : Guarded r c s t pc)
    (ret : ToolsArgs.Returned lib a u m x) (d : Delta t.external m P) :
    CallResult c t u j P := by
  have delta : Delta t.external u.external P := ret.mem.symm ▸ d
  refine ⟨⟨ret.ready,ret.rip.trans l.top,h.wide,(delta.live h.saved.live).code h.pin⟩,
    (walk_one l.pushed.step).join ret.path.path,delta,?_,?_⟩
  · rw [ret.sp,l.pushed.sp,pushAddr,BitVec.sub_add_cancel]
  intro d hd
  have ns := (show ∀ e ∈ preserved, e ≠ 4 by decide) d hd
  rw [ret.saved d hd,l.pushed.keep d (by simpa using ns)]

theorem Guarded.compare (h : Guarded r c s t pc)
    (push : DataWritable t (pushAddr t) 8 → ∃ u, Pushed t u 0x9e (pcAt j))
    (src : Static t.external (gpr t 7) xs) (right : Static t.external (gpr t 6) ys)
    (count : gpr t 2 = word xs.length) (len : xs.length = ys.length)
    (target : (pcAt j).toNat < 0x100100000 := by decide) :
    ∃ u, CallResult c t u j (Below t 16) ∧ (dword u 0 = 0 ↔ xs = ys) := by
  obtain ⟨a,w⟩ := push h.push
  have rt := h.free 16
  have := src.low
  have := right.low
  refine compareCall w h.pin h.wide (h.limit j target) h.saved.live rt src.toBuffer
    right.toBuffer ?_ ?_ count len
  all_goals unfold Space at rt; unfold Below; intros; omega

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
