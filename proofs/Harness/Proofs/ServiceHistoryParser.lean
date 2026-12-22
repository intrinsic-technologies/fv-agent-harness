import Harness.Proofs.ServiceHistoryEat
import Harness.Proofs.ServiceHistoryImage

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

def Constants (m : σ) :=
  ∀ i, 0x27000 ≤ i → i < 0x2d498 → PhysicalMemory.read m (pcAt i) = some (atOffset (0x1000 + i))

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem constantAddr (hi : i < 0x2d498) : (pcAt i).toNat = 0x100000000 + i :=
  addr entry i (by change 0x100000000 + _ < _; omega)

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Constants.buffer (l : Constants m) (pin : RoSlice n bs) : Buffer m (pcAt n) bs := by
  obtain ⟨lo,hi,ok⟩ := pin
  refine ⟨.inr (.inl ?_),?_⟩
  · have pos : (pcAt n).toNat = 0x100000000 + n :=
      addr entry n (by change 0x100000000 + _ < _; omega)
    omega
  intro i lt
  have eq := l (n+i) (by omega) (by omega)
  rw [ok ⟨i,lt⟩,pcAt,BitVec.ofNat_add,← BitVec.add_assoc] at eq
  exact eq

theorem Constants.move (l : Constants m) (d : Delta m m' P)
    (off : ∀ j, 0x100027000 ≤ j → j < 0x10002d498 → ¬ P j) : Constants m' := by
  intro i lo hi
  have pos := constantAddr hi
  rw [d.keep _ (off _ (by omega) (by omega)),l _ lo hi]

structure ParserArgs (s : X86.State σ) (p : Word) (xs : Bytes) : Prop where
  start : Start s
  space : Space s 192
  view : View s.external (gpr s 7) p xs
  above : (stackPtr s).toNat + 8 ≤ (gpr s 7).toNat
  constants : Constants s.external

def Writes (s : X86.State σ) (j : Nat) := Below s 120 j ∨ Span (gpr s 7) 12 j

structure Active (c : Region) (s t : X86.State σ) (pc : Nat) : Prop extends Binary.Site c t pc where
  path : Walk s t
  saved : Saved s t.external true 6
  delta : Delta s.external t.external (Writes s)
  sp : stackPtr t = slotSP s 7
  above : (stackPtr s).toNat + 8 ≤ (gpr s 7).toNat
  stack : (gpr s 7).toNat + 12 ≤ 0x103ff0000
  space : Space s 192
  ro : Constants s.external

theorem Active.constants (h : Active c s t pc) : Constants t.external := by
  have space := h.space
  have loc := h.above
  unfold Space at space
  exact h.ro.move h.delta (by unfold Writes Below Span; intros; omega)

theorem Active.region (h : Active c s t pc) :
    (stackPtr t).toNat = (stackPtr s).toNat - 56 := by
  rw [h.sp]; exact h.space.slot 7 (by decide)

theorem Active.free (h : Active c s t pc) : Space t 136 := by
  have f := h.region
  have room := h.space
  unfold Space at *; omega

theorem Active.room (h : Active c s t pc) : DataWritable t (pushAddr t) 8 := by
  have f := h.free
  have pos := f.push (by decide)
  unfold Space at f
  exact h.saved.live.write (.inr (by omega))

theorem Active.move (h : Active c s t pc) (p : Cursor c t u i)
    (same : gpr u 4 = gpr t 4) : Active c s u i :=
  ⟨p.toSite,h.path.join p.path,p.mem.symm ▸ h.saved,p.mem.symm ▸ h.delta,
   same.trans h.sp,h.above,h.stack,h.space,h.ro⟩

theorem Active.exit (h : Active c s t pc) (p : Cursor c t u i)
    (sp : gpr u 4 = gpr t 4 + 8) (eax : gpr u 0 = x) :
    Exit c s u i true 6 t.external x (gpr u 2) := by
  refine ⟨p.toSite,h.path.join p.path,h.saved,p.mem,?_,?_,eax,rfl⟩
  · change gpr u 4 = _
    rw [sp,show gpr t 4 = slotSP s 7 from h.sp,slotSP]; exact BitVec.sub_add_cancel _ _
  · intro r hr off
    have all : ∀ j ∈ preserved, ∃ i : Fin 6, j = reg true i.val := by decide
    obtain ⟨i,eq⟩ := all r hr
    exact False.elim (off _ i.isLt eq)

theorem Active.commit (h : Active c s t pc) (pin : c.found image)
    (step : stepTo t u) (ready : ReadyToStep u) (rip : u.RIP = pcAt i)
    (same : gpr u 4 = gpr t 4) (d : Delta t.external u.external P)
    (owner : ∀ j, P j → Below t 64 j ∨ Span (stackPtr t) 8 j ∨ Span (gpr s 7) 12 j) :
    Active c s u i := by
  have f := h.region
  have room := h.space
  have above := h.above
  unfold Space at room
  refine ⟨⟨ready,rip,h.wide,(d.live h.saved.live).code pin⟩,h.path.join (walk_one step),
    h.saved.later d (by decide) ?_,h.delta.trans (d.widen ?_),same.trans h.sp,
    above,h.stack,h.space,h.ro⟩
  · intro j a b p
    have := owner j p
    unfold Below Span at this
    omega
  · intro j p
    have := owner j p
    unfold Writes Below Span at *
    omega

variable [Separate σ]

theorem activeStart (h : Saving c s t pc true 6) (args : ParserArgs s p xs)
    (pin : c.found image)
    (push : DataWritable t (pushAddr t) 8 → ∃ u, Pushed t u i (gpr t 0)) :
    ∃ u, Active c s u i ∧ View u.external (gpr s 7) p xs ∧ Keep t u [4] := by
  have sp : (stackPtr t).toNat = (stackPtr s).toNat - 48 := by
    rw [h.sp]; exact args.space.slot 6 (by decide)
  have space := args.space
  have rt : Space t 8 := by unfold Space at *; omega
  have pos := rt.push (by decide)
  have above := args.above
  unfold Space at space
  obtain ⟨u,w⟩ := push (h.saved.live.write (.inr (by omega)))
  have d := callDelta w rt (by decide)
  have delta : Delta s.external u.external (Below s 56) :=
    (h.delta.widen (by unfold Spilled Below; intros; omega)).trans
      (d.widen (by unfold Below; intros; omega))
  refine ⟨u,⟨⟨w.ready,w.rip,h.wide,(d.live h.saved.live).code pin⟩,h.path.join (walk_one w.step),
    h.saved.later d (by decide) (by unfold Below; intros; omega),
    delta.widen (by unfold Writes Below; intros; left; omega),?_,above,args.view.stack.2,
    args.space,args.constants⟩,args.view.below delta (by unfold Space; omega) (by omega),w.keep⟩
  rw [w.sp,pushAddr,h.sp]; rfl

def EatWrites (s : X86.State σ) (j : Nat) := Below s 64 j ∨ Span (gpr s 7) 12 j

structure Ate (c : Region) (s t : X86.State σ) (pc : Nat) (p : Word) (xs pat : Bytes)
    (r : Option Bytes) : Prop extends CallResult c s t pc (EatWrites s) where
  value : gpr t 0 = Eat.verdict r
  view : Eat.After t.external (gpr s 7) p xs pat r

theorem eatCall [StackModel σ] (w : Pushed s t 0x2a1a (pcAt j)) (pin : c.found image)
    (wide : 0x100100000 ≤ memoryLimit σ) (target : (pcAt j).toNat < memoryLimit σ)
    (l : Layout s.external) (room : Space s 136) (cur : View s.external (gpr s 7) p xs)
    (above : (stackPtr s).toNat ≤ (gpr s 7).toNat)
    (data : Buffer s.external (gpr s 6) pat)
    (free : ∀ k, (gpr s 6).toNat ≤ k → k < (gpr s 6).toNat + pat.length → ¬ Below s 64 k)
    (small : pat.length < 2^32) (len : dword s 2 = word32 pat.length) :
    ∃ u, Ate c s u j p xs pat (eat xs pat) := by
  have f := room.push (by decide)
  have sp := congrArg BitVec.toNat w.sp
  have d := callDelta w room (by decide)
  have start := callStart w room l target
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
  obtain ⟨u,h⟩ := Eat.eat_ret ⟨w.ready,w.rip,wide,start.layout.code Eat.found⟩ args
  have delta : Delta s.external u.external (EatWrites s) :=
    (d.widen (by unfold EatWrites Below; intros; left; omega)).trans
      (h.delta.widen (by unfold Eat.Writes EatWrites Below Span; rw [loc]; intros; omega))
  refine ⟨u,⟨⟨h.back.ready,?_,wide,(delta.live l).code pin⟩,
    (walk_one w.step).join h.back.path,delta,?_,?_⟩,h.back.value,?_⟩
  · rw [h.back.rip]; change memLoad t.external (stackPtr t) 64 = _
    rw [w.sp,w.slot]
  · rw [h.back.sp,w.sp,pushAddr,BitVec.sub_add_cancel]
  · intro r hr
    have ns := (show ∀ e ∈ preserved, e ≠ 4 by decide) r hr
    rw [h.back.saved r hr,w.keep r (by simpa using ns)]
  · rw [← loc]; exact h.view

structure Matched (c : Region) (s t u : X86.State σ) (pc : Nat)
    (p : Word) (xs pat : Bytes) (r : Option Bytes) : Prop where
  point : Active c s u pc
  kept : ∀ i ∈ preserved, gpr u i = gpr t i
  value : gpr u 0 = Eat.verdict r
  view : Eat.After u.external (gpr s 7) p xs pat r
  change : Delta t.external u.external (fun j => Below t 64 j ∨ Span (gpr s 7) 12 j)

theorem Active.compare [StackModel σ] (h : Active c s t pc) (pin : c.found image)
    (target : (pcAt j).toNat < memoryLimit σ)
    (invoke : DataWritable t (pushAddr t) 8 → ∃ u, Pushed t u 0x2a1a (pcAt j))
    (cur : View t.external (gpr s 7) p xs) (loc : gpr t 7 = gpr s 7)
    (data : Buffer t.external (gpr t 6) pat)
    (free : ∀ k, (gpr t 6).toNat ≤ k → k < (gpr t 6).toNat + pat.length → ¬ Below t 64 k)
    (small : pat.length < 2^32) (len : dword t 2 = word32 pat.length) :
    ∃ u, Matched c s t u j p xs pat (eat xs pat) := by
  obtain ⟨a,w⟩ := invoke h.room
  have sp := h.region
  have space := h.space
  have above := h.above
  unfold Space at space
  obtain ⟨u,k⟩ := eatCall w pin h.wide target h.saved.live h.free
    (by rw [loc]; exact cur) (by rw [loc]; omega) data free small len
  have delta := k.delta
  unfold EatWrites at delta
  rw [loc] at delta
  refine ⟨u,⟨k.toSite,h.path.join k.path,h.saved.later delta (by decide) ?_,
    h.delta.trans (delta.widen ?_),k.sp.trans h.sp,h.above,h.stack,h.space,h.ro⟩,
    k.saved,k.value,by rw [← loc]; exact k.view,delta⟩
  · unfold Below Span; intros; omega
  · unfold Writes Below Span; intros; omega

theorem Active.literal [StackModel σ] (h : Active c s t pc) (pin : c.found image)
    (target : (pcAt j).toNat < memoryLimit σ)
    (invoke : DataWritable t (pushAddr t) 8 → ∃ u, Pushed t u 0x2a1a (pcAt j))
    (cur : View t.external (gpr s 7) p xs) (loc : gpr t 7 = gpr s 7)
    (raw : RoSlice n pat) (ptr : gpr t 6 = pcAt n) (len : dword t 2 = word32 pat.length) :
    ∃ u, Matched c s t u j p xs pat (eat xs pat) := by
  have hi := raw.2.1
  have sp := h.free
  unfold Space at sp
  refine h.compare pin target invoke cur loc ?_ ?_ (by omega) len
  · rw [ptr]; exact h.constants.buffer raw
  · have addr' : (pcAt n).toNat = 0x100000000 + n :=
      addr entry n (by change 0x100000000 + _ < _; omega)
    rw [ptr]; unfold Below; intros; omega

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
