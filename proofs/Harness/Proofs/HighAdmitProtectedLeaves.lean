import Harness.Proofs.HighAdmitProtectedWork
import Harness.Proofs.HighTextProtectedSpec
import Harness.Proofs.HighAdmitProtectedCopy
import Harness.Proofs.ServiceHistoryCopy
import Harness.Proofs.HighAdmitProtectedLength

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

open ServiceElf.Transport (ProtectedWalk SafeReturn protectedStrlenRet protectedMemcpyRet)
open ToolsArgs (writePrefix)

variable [Separate σ] [StackModel σ]

omit [StackModel σ] in
theorem ProtectedGuarded.leaf (h : ProtectedGuarded r c s t pc) (pin : lib.found image)
    (push : DataWritable t (pushAddr t) 8 → ∃ u, CertPush t u dest (pcAt j))
    (target : (pcAt j).toNat < 0x100100000)
    (entry : PrivatePC (pcAt dest) := by decide) : ∃ a, Leaf t a dest j lib ∧ ProtectedWalk t a := by
  obtain ⟨a,w⟩ := push h.push
  have room := h.free 16
  have pos := room.push (by decide)
  have rt : Space a 8 := by unfold Space at *; rw [w.sp]; omega
  have nt := rt.push (by decide)
  have call := callDelta w.toPushed room (by decide)
  have live := call.live h.saved.live
  have top : stackTop a = pcAt j := by
    change memLoad a.external (stackPtr a) 64 = _
    rw [w.sp,w.slot]
  refine ⟨a,⟨w.toPushed,⟨w.ready,w.rip,h.wide,live.code pin⟩,
    live.lib rt (by rw [top]; exact h.limit j target) pin,top,rt,live,call,?_⟩,w.secure room (by decide) entry⟩
  unfold Space at room rt
  rw [w.sp] at nt
  exact (call.widen (by unfold Below; intros; omega)).trans
    ((storeDelta _ a (gpr a 5) (x := pushAddr a) (.inr (by omega))).widen
      (by unfold Span Below; intros; omega))

theorem ProtectedGuarded.scan (h : ProtectedGuarded r c s t pc) (text : ProtectedText)
    (push : DataWritable t (pushAddr t) 8 → ∃ u, CertPush t u 0x2960 (pcAt j))
    (src : Static t.external (gpr t 7) bs) (len : dword t 6 = word32 bs.length)
    (small : bs.length < 2^32)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, ProtectedCallResult c t u j (Below t 16) ∧
      gpr u 0 = (if Harness.text bs then 1 else 0) := by
  obtain ⟨a,l,enter⟩ := h.leaf Text.found push target
  have input := src.below l.call (h.free 8)
  have sp := l.space.push (by decide)
  have room := l.space
  have rd : DataReadable a (stackPtr a) 8 :=
    l.live.read (.inl (.inr (by unfold Space at room; omega)))
  have under : (gpr a 7).toNat + bs.length ≤ (pushAddr a).toNat := by
    have := src.low
    rw [l.pushed.keep 7 (by decide)]
    unfold Space at room
    omega
  have scan : Text.Scan a bs := ⟨by rw [dword,l.pushed.keep 6 (by decide)]; exact len,
    small,by rw [l.pushed.keep 7 (by decide)]; exact l.live.source input.data input.range⟩
  obtain ⟨u,ret,cert⟩ := text.text l.site l.layout rd scan under (by rw [l.top]; exact safe)
    l.space (by rw [l.top]; exact away)
  refine ⟨u,⟨l.back h.toGuarded ret ?_,enter.join cert⟩,ret.value⟩
  unfold Text.after
  split
  · exact l.call.widen (by unfold Below; intros; omega)
  exact l.spill

theorem ProtectedGuarded.strlen (h : ProtectedGuarded r c s t pc)
    (push : DataWritable t (pushAddr t) 8 → ∃ u, CertPush t u 0xc8 (pcAt j))
    (src : Static t.external (gpr t 7) (bs ++ [0])) (clean : 0 ∉ bs)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, ProtectedCallResult c t u j (Below t 16) ∧ gpr u 0 = word bs.length := by
  obtain ⟨a,l,enter⟩ := h.leaf Ulib.strlenFound push target
  obtain ⟨u,ret,cert⟩ := protectedStrlenRet (xs := bs) l.space
    (by rw [l.top]; exact away) l.site l.layout (by
    intro u eq
    have d : Delta t.external u.external (Below t 16) := eq.symm ▸ l.spill
    have input := src.below d (h.free 16)
    rw [l.pushed.keep 7 (by decide)]
    exact ⟨(d.live h.saved.live).source input.data input.range,clean⟩) (by rw [l.top]; exact safe)
  exact ⟨u,⟨l.back h.toGuarded ret l.spill,enter.join cert⟩,ret.value⟩

theorem ProtectedGuarded.compare (h : ProtectedGuarded r c s t pc)
    (push : DataWritable t (pushAddr t) 8 → ∃ u, CertPush t u 0x9e (pcAt j))
    (src : Static t.external (gpr t 7) xs) (right : Static t.external (gpr t 6) ys)
    (count : gpr t 2 = word xs.length) (len : xs.length = ys.length)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, ProtectedCallResult c t u j (Below t 16) ∧ (dword u 0 = 0 ↔ xs = ys) := by
  obtain ⟨a,w⟩ := push h.push
  have rt := h.free 16
  have := src.low
  have := right.low
  refine protectedCompareCall w h.pin h.wide (h.limit j target) h.saved.live rt src.toBuffer
    right.toBuffer ?_ ?_ count len safe away
  all_goals unfold Space at rt; unfold Below; intros; omega

theorem ProtectedGuarded.copy (h : ProtectedGuarded r c s t pc)
    (push : DataWritable t (pushAddr t) 8 → ∃ u, CertPush t u 0x1f (pcAt j))
    (src : Static t.external (gpr t 6) xs) (dest : Dest (gpr t 7) xs.length)
    (sep : (gpr t 6).toNat + xs.length ≤ (gpr t 7).toNat ∨
      (gpr t 7).toNat + xs.length ≤ (gpr t 6).toNat)
    (count : gpr t 2 = word xs.length)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, ProtectedGuarded r c s u j ∧ ProtectedCallResult c t u j (CopyWrites t (gpr t 7) xs.length) ∧
      Resident u.external (gpr t 7) xs := by
  obtain ⟨a,l,enter⟩ := h.leaf Ulib.memcpyFound push target
  have live := l.spill.live h.saved.live
  have ga := l.pushed.keep 7 (by decide)
  have gb := l.pushed.keep 6 (by decide)
  have ok : Dest (gpr a 7) xs.length := ga.symm ▸ dest
  have input : ToolsArgs.CopyInput a xs := copySource live ok
    (by rw [gb]; exact src.below l.spill (h.free 16)) (by rw [ga,gb]; exact sep)
  obtain ⟨u,ret,cert⟩ := protectedMemcpyRet l.space (by rw [l.top]; exact away)
    (fun _ lt => ok.byte lt) l.site (l.write h.saved.live ok) input
    ((l.pushed.keep 2 (by decide)).trans count) (by have := src.low; omega) (by rw [l.top]; exact safe)
  have d : Delta t.external (writePrefix a xs xs.length) (CopyWrites t (gpr t 7) xs.length) :=
    (l.spill.widen (fun _ f => .inl f)).trans
      ((prefixDelta ok (Nat.le_refl _)).widen (fun _ f => .inr (ga ▸ f)))
  have call : ProtectedCallResult c t u j (CopyWrites t (gpr t 7) xs.length) :=
    ⟨l.back h.toGuarded ret d,enter.join cert⟩
  have sp := h.region
  have depth := h.space
  have lim := r.bounds
  unfold Space at depth
  unfold Dest at dest
  refine ⟨u,h.later (h.toProtectedWork.call call ?_ (call.delta.zeroWord (by
    unfold Free CopyWrites Below Span; intros; omega))) call.delta ?_,call,?_⟩
  · unfold CopyWrites Below Span LocalWrite; intros; omega
  · unfold Free CopyWrites Below Span; intros; omega
  rw [ret.mem,← ga]
  simpa only [List.take_length] using prefixBytes live ok (Nat.le_refl _)

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
