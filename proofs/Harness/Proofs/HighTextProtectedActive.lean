import Harness.Proofs.HighTextProtectedFrame
import Harness.Proofs.HighTextProtectedSpec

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
variable {p : Word} {pat : Bytes} {r : Option Bytes} {pc : Nat}

open Transport (CertWalk ProtectedWalk SafeReturn)
variable {stop : Nat}

structure ProtectedActive (c : Region) (s t : X86.State σ) (pc : Nat) : Prop extends Active c s t pc where
  guard : ProtectedWalk s t
  safe : SafeReturn (stackTop s)

def ProtectedEatContract (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] : Prop :=
  ∀ {s : X86.State σ} {p : Word} {xs pat : Bytes},
    Binary.Site Eat.code s 0x2a1a → Eat.Args s p xs pat → SafeReturn (stackTop s) →
    PrivatePC (stackTop s) →
    ∃ t, Eat.Done s t p xs pat (eat xs pat) ∧ ProtectedWalk s t

def BothResult (s : X86.State σ) (stop : Nat) (r : Option Bytes) : Prop :=
  ∃ t, Parsed s t stop r ∧ CertWalk s t ∧ (PrivatePC (stackTop s) → ProtectedWalk s t)

theorem ProtectedActive.move (h : ProtectedActive c s t pc) (p : PrivateCursor c t u i)
    (same : gpr u 4 = gpr t 4) : ProtectedActive c s u i :=
  ⟨h.toActive.move p.toCursor same,h.guard.join p.secure,h.safe⟩

theorem ProtectedActive.exit (h : ProtectedActive c s t pc) (p : PrivateCursor c t u i)
    (sp : gpr u 4 = gpr t 4 + 8) (eax : gpr u 0 = x) :
    ProtectedExit c s u i true 6 t.external x (gpr u 2) :=
  ⟨h.toActive.exit p.toCursor sp eax,h.guard.join p.secure,h.safe⟩

theorem ProtectedActive.resultBoth (h : ProtectedActive c s t i) (back : Back s u (Eat.verdict r) x)
    (e : u.external = t.external) (view : ReturnedView t.external (gpr s 7) stop r)
    (walk : CertWalk s u) (held : PrivatePC (stackTop s) → ProtectedWalk s u) :
    BothResult s stop r :=
  ⟨u,⟨back.size.symm ▸ back,e.symm ▸ h.delta,e.symm ▸ view⟩,walk,held⟩

theorem ProtectedActive.put [Separate σ] (h : ProtectedActive c s t i) (pin : c.found image)
    {value : BitVec n} (w : CertPut t u j x value) (ok : Writable x (n/8))
    (owner : ∀ l, Span x (n/8) l → Span (stackPtr t) 8 l ∨ Span (gpr s 7) 12 l)
    (away : PrivatePC (pcAt j) := by decide) :
    ProtectedActive c s u j :=
  ⟨h.toActive.put pin w.toPutBlock ok owner,h.guard.join (w.secure ok away),h.safe⟩

variable [Separate σ]

theorem protectedActiveStart (h : ProtectedSaving c s t pc true 6) (args : ParserArgs s p xs)
    (pin : c.found image)
    (push : DataWritable t (pushAddr t) 8 → ∃ u, CertPush t u i (gpr t 0))
    (safe : SafeReturn (stackTop s))
    (away : PrivatePC (pcAt i) := by decide) :
    ∃ u, ProtectedActive c s u i ∧ View u.external (gpr s 7) p xs ∧ Keep t u [4] := by
  have sp : (stackPtr t).toNat = (stackPtr s).toNat - 48 := by
    rw [h.sp]; exact args.space.slot 6 (by decide)
  have space := args.space
  have rt : Space t 8 := by unfold Space at *; omega
  have pos := rt.push (by decide)
  have above := args.above
  unfold Space at space
  obtain ⟨u,w⟩ := push (h.saved.live.write (.inr (by omega)))
  have d := callDelta w.toPushed rt (by decide)
  have delta : Delta s.external u.external (Below s 56) :=
    (h.delta.widen (by unfold Spilled Below; intros; omega)).trans
      (d.widen (by unfold Below; intros; omega))
  refine ⟨u,⟨⟨⟨w.ready,w.rip,h.wide,(d.live h.saved.live).code pin⟩,h.path.join (walk_one w.step),
    h.saved.later d (by decide) (by unfold Below; intros; omega),
    delta.widen (by unfold Writes Below; intros; left; omega),?_,above,args.view.stack.2,
    args.space,args.constants⟩,h.guard.join (w.secure rt (by decide) away),safe⟩,
    args.view.below delta (by unfold Space; omega) (by omega),w.keep⟩
  rw [w.sp,pushAddr,h.sp]; rfl

theorem protectedEatCall (ok : ProtectedEatContract σ) (w : CertPush s t 0x2a1a (pcAt j)) (pin : c.found image)
    (wide : 0x100100000 ≤ memoryLimit σ) (target : (pcAt j).toNat < memoryLimit σ)
    (l : Layout s.external) (room : Space s 136) (cur : View s.external (gpr s 7) p xs)
    (above : (stackPtr s).toNat ≤ (gpr s 7).toNat)
    (data : Buffer s.external (gpr s 6) pat)
    (free : ∀ k, (gpr s 6).toNat ≤ k → k < (gpr s 6).toNat + pat.length → ¬ Below s 64 k)
    (small : pat.length < 2^32) (len : dword s 2 = word32 pat.length)
    (safe : SafeReturn (pcAt j) := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, Ate c s u j p xs pat (eat xs pat) ∧ ProtectedWalk s u := by
  have guardStep := w.secure room (by decide)
  have f := room.push (by decide)
  have sp := congrArg BitVec.toNat w.sp
  have d := callDelta w.toPushed room (by decide)
  have start := callStart w.toPushed room l target
  have loc := w.keep 7 (by decide)
  unfold Space at room
  have args : Eat.Args t p xs pat := by
    refine ⟨start,?_,?_,?_,?_,small,?_⟩
    · rw [loc]; exact cur.below d (by unfold Space; omega) above
    · rw [loc]; omega
    · rw [w.keep 6 (by decide)]
      exact data.move d (by intro k a b; have := free k a b; unfold Below at *; omega)
    · rw [w.keep 6 (by decide)]
      intro k a b; have := free k a b; unfold Below at *; omega
    · rw [dword,w.keep 2 (by decide)]; exact len
  have top : stackTop t = pcAt j := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [w.sp,w.slot]
  obtain ⟨u,h,walk⟩ := ok ⟨w.ready,w.rip,wide,start.layout.code Eat.found⟩ args
    (by rw [top]; exact safe) (by rw [top]; exact away)
  have delta : Delta s.external u.external (EatWrites s) :=
    (d.widen (by unfold EatWrites Below; intros; left; omega)).trans
      (h.delta.widen (by unfold Eat.Writes EatWrites Below Span; rw [loc]; intros; omega))
  refine ⟨u,⟨⟨⟨h.back.ready,?_,wide,(delta.live l).code pin⟩,
    (walk_one w.step).join h.back.path,delta,?_,?_⟩,h.back.value,?_⟩,guardStep.join walk⟩
  · rw [h.back.rip]; change memLoad t.external (stackPtr t) 64 = _
    rw [w.sp,w.slot]
  · rw [h.back.sp,w.sp,pushAddr,BitVec.sub_add_cancel]
  · intro r hr
    have ns := (show ∀ e ∈ preserved, e ≠ 4 by decide) r hr
    rw [h.back.saved r hr,w.keep r (by simpa using ns)]
  · rw [← loc]; exact h.view

structure ProtectedMatched (c : Region) (s t u : X86.State σ) (pc : Nat)
    (p : Word) (xs pat : Bytes) (r : Option Bytes) : Prop where
  point : ProtectedActive c s u pc
  kept : ∀ i ∈ preserved, gpr u i = gpr t i
  value : gpr u 0 = Eat.verdict r
  view : Eat.After u.external (gpr s 7) p xs pat r
  change : Delta t.external u.external (fun j => Below t 64 j ∨ Span (gpr s 7) 12 j)

omit [Separate σ] in
theorem ProtectedMatched.toMatched (h : ProtectedMatched c s t u j p xs pat r) :
    Matched c s t u j p xs pat r :=
  ⟨h.point.toActive,h.kept,h.value,h.view,h.change⟩

omit [Separate σ] in
theorem ProtectedMatched.remaining (h : ProtectedMatched c s t u j p xs pat (eat xs pat))
    (end_ : p.toNat + xs.length = stop) (input : View t.external (gpr s 7) p xs) :
    Remaining u.external (gpr s 7) stop ((eat xs pat).getD xs) :=
  h.toMatched.remaining end_ input

private theorem compareProtectedWalk (ok : ProtectedEatContract σ) (h : Active c s t pc) (pin : c.found image)
    (target : (pcAt j).toNat < memoryLimit σ)
    (invoke : DataWritable t (pushAddr t) 8 → ∃ u, CertPush t u 0x2a1a (pcAt j))
    (cur : View t.external (gpr s 7) p xs) (loc : gpr t 7 = gpr s 7)
    (data : Buffer t.external (gpr t 6) pat)
    (free : ∀ k, (gpr t 6).toNat ≤ k → k < (gpr t 6).toNat + pat.length → ¬ Below t 64 k)
    (small : pat.length < 2^32) (len : dword t 2 = word32 pat.length)
    (safe : SafeReturn (pcAt j)) (away : PrivatePC (pcAt j)) :
    ∃ u, Matched c s t u j p xs pat (eat xs pat) ∧ ProtectedWalk t u := by
  obtain ⟨a,w⟩ := invoke h.room
  have sp := h.region
  have space := h.space
  have above := h.above
  unfold Space at space
  obtain ⟨u,k,walk⟩ := protectedEatCall ok w pin h.wide target h.saved.live h.free
    (by rw [loc]; exact cur) (by rw [loc]; omega) data free small len safe away
  have delta := k.delta
  unfold EatWrites at delta
  rw [loc] at delta
  refine ⟨u,⟨⟨k.toSite,h.path.join k.path,h.saved.later delta (by decide) ?_,
    h.delta.trans (delta.widen ?_),k.sp.trans h.sp,h.above,h.stack,h.space,h.ro⟩,
    k.saved,k.value,by rw [← loc]; exact k.view,delta⟩,walk⟩
  · unfold Below Span; intros; omega
  · unfold Writes Below Span; intros; omega

theorem ProtectedActive.compare (h : ProtectedActive c s t pc) (ok : ProtectedEatContract σ) (pin : c.found image)
    (target : (pcAt j).toNat < memoryLimit σ)
    (invoke : DataWritable t (pushAddr t) 8 → ∃ u, CertPush t u 0x2a1a (pcAt j))
    (cur : View t.external (gpr s 7) p xs) (loc : gpr t 7 = gpr s 7)
    (data : Buffer t.external (gpr t 6) pat)
    (free : ∀ k, (gpr t 6).toNat ≤ k → k < (gpr t 6).toNat + pat.length → ¬ Below t 64 k)
    (small : pat.length < 2^32) (len : dword t 2 = word32 pat.length)
    (safe : SafeReturn (pcAt j) := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, ProtectedMatched c s t u j p xs pat (eat xs pat) := by
  obtain ⟨u,k,walk⟩ := compareProtectedWalk ok h.toActive pin target invoke cur loc data free small len safe away
  exact ⟨u,⟨k.point,h.guard.join walk,h.safe⟩,k.kept,k.value,k.view,k.change⟩

theorem ProtectedActive.literal (h : ProtectedActive c s t pc) (ok : ProtectedEatContract σ) (pin : c.found image)
    (target : (pcAt j).toNat < memoryLimit σ)
    (invoke : DataWritable t (pushAddr t) 8 → ∃ u, CertPush t u 0x2a1a (pcAt j))
    (cur : View t.external (gpr s 7) p xs) (loc : gpr t 7 = gpr s 7)
    (raw : RoSlice n pat) (ptr : gpr t 6 = pcAt n) (len : dword t 2 = word32 pat.length)
    (safe : SafeReturn (pcAt j) := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, ProtectedMatched c s t u j p xs pat (eat xs pat) := by
  have hi := raw.2.1
  have sp := h.free
  unfold Space at sp
  refine h.compare ok pin target invoke cur loc ?_ ?_ (by omega) len safe away
  · rw [ptr]; exact h.constants.buffer raw
  · have addr' : (pcAt n).toNat = 0x100000000 + n :=
      addr entry n (by change 0x100000000 + _ < _; omega)
    rw [ptr]; unfold Below; intros; omega

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
