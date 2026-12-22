import Harness.Proofs.ToolsSharedString

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools ToolsArgs

variable {m m' m'' : Mem} {s t a u : CPU} {x y : Word} {P Q : Nat → Prop}
  {n i j k : Nat} {b : UInt8} {xs ys raw out buf : Bytes} {c : Region}

variable {eax : BitVec 32}

theorem putAway (m : Mem) (x : Word) {n : Nat} (v : BitVec n) (y : Word) (w : Nat)
    (ok : 0x103ef0000 ≤ x.toNat ∧ x.toNat+n/8 ≤ 2^64 ∧ y.toNat+w/8 ≤ 2^64 ∧
      (y.toNat+w/8 ≤ x.toNat ∨ x.toNat+n/8 ≤ y.toNat)) :
    memLoad (memStore m x v) y w = memLoad m y w :=
  (change m x v (by omega)).load _ _ ok.2.2.1 (by unfold SpanAt; intros; omega)

theorem pairInv (e : StringSite s raw) (p : PairFrame s a raw out xs k m eax) :
    StrInv s (k+1) out a.external := by
  have := e.room.1
  have ax := e.save (v := 68) (by decide)
  have si := e.save (v := 64) (by decide)
  have di := e.save (v := 56) (by decide)
  have call := e.callSP
  have h := stringInv e p.saved
  rw [p.mem]
  unfold pairMemory
  apply StrInv.slot _ e _ (by omega) (by omega)
  apply StrInv.slot _ e _ (by omega) (by omega)
  apply StrInv.consume _ e
  apply StrInv.slot _ e _ (by omega) (by omega)
  exact h.slot e _ (by omega) (by omega)

theorem pairTop (e : StringSite s raw) (p : PairFrame s a raw out xs k m eax) :
    stackTop a = pcAt 0xcfe := by
  have := e.room.1
  have ax := e.save (v := 68) (by decide)
  have si := e.save (v := 64) (by decide)
  have di := e.save (v := 56) (by decide)
  have call := e.callSP
  have := e.room.2
  have h := stringInv e p.saved
  have h₁ := h.slot (x := slotSP s 1 + (-68#64)) e eax (by omega) (by omega)
  have h₂ := h₁.slot (x := slotSP s 1 + (-64#64)) e
    (gpr s 6 + BitVec.ofNat 64 out.length) (by omega) (by omega)
  have h₃ := (h₂.consume e).slot (x := slotSP s 1 + (-56#64)) e (gpr s 7) (by omega) (by omega)
  change memLoad a.external (stackPtr a) 64 = _
  rw [p.sp,p.mem]
  exact (h₃.mem e).self _ _ (.inr (by omega)) (by decide) (by decide)

theorem pairNested (e : StringSite s raw) (p : PairFrame s a raw out xs k m eax) :
    CodeIn hex4Code.code a ∧ HexLayout a xs := by
  have h := pairInv e p
  have l := h.mem e
  have pos : startPtr a = inputPtr s (k+1) := by rw [startPtr,p.src,h.cur]
  have lo := e.lower
  have hi := e.upper
  have len := p.len
  have eq : (startPtr a).toNat = (startPtr s).toNat + (k+1) := by
    rw [pos]; exact bump_nat _ _ (by omega)
  refine ⟨l.code hex4Found,hexLayout (e.hex p.sp p.src p.dest) l ?_
    (by omega) (by omega) ?_ (by rw [pairTop e p]; decide)⟩
  · have split : raw.take (k+1) ++ xs = raw := by rw [← p.suffix,List.take_append_drop]
    have resident := h.input e
    conv at resident => rhs; rw [← split]
    have tail := resident.tail
    rw [List.length_take,Nat.min_eq_left (by omega)] at tail
    rw [pos]; exact tail
  · rw [p.src,h.limit e,← len,input_add,← pos]; rfl

theorem pairSaved (e : StringSite s raw) (p : PairFrame s a raw out xs k m eax) :
    memLoad a.external (slotSP s 1 + (-56#64)) 64 = gpr s 7 ∧
    memLoad a.external (slotSP s 1 + (-64#64)) 64 = gpr s 6 + BitVec.ofNat 64 out.length := by
  have := e.room.1
  have := e.room.2
  have := e.cursor
  have := e.top
  have ax := e.save (v := 68) (by decide)
  have si := e.save (v := 64) (by decide)
  have di := e.save (v := 56) (by decide)
  have call := e.callSP
  have h := stringInv e p.saved
  have h₁ := h.slot (x := slotSP s 1 + (-68#64)) e eax (by omega) (by omega)
  have h₂ := h₁.slot (x := slotSP s 1 + (-64#64)) e
    (gpr s 6 + BitVec.ofNat 64 out.length) (by omega) (by omega)
  rw [p.mem]
  unfold pairMemory
  constructor
  · rw [putAway _ _ _ _ _ (by omega)]
    exact ((h₂.consume e).mem e).self _ _ (.inr (by omega)) (by decide) (by decide)
  · rw [putAway _ _ _ _ _ (by omega),putAway _ _ _ _ _ (by omega),putAway _ _ _ _ _ (by omega)]
    exact (h₁.mem e).self _ _ (.inr (by omega)) (by decide) (by decide)

theorem pairRestore (e : StringSite s raw) (p : PairFrame s a raw out xs k m eax)
    (eq : t.external = finalHexMemory a xs) : RestoredSlots s t out (hex4 xs).written := by
  have h := e.hex p.sp p.src p.dest
  have ok := (pairInv e p).mem e
  have d := finalChange h xs
  have l : Loaded t.external := eq.symm ▸ d.live ok
  have := e.room.1
  have := e.room.2
  have := e.cursor
  have src := congrArg BitVec.toNat p.src
  have := h.dest
  have := h.push
  have call := e.callSP
  rw [← p.sp] at call
  have ax := e.save (v := 68) (by decide)
  have si := e.save (v := 64) (by decide)
  have di := e.save (v := 56) (by decide)
  have dst := e.save (v := 44) (by decide)
  refine ⟨l.read (.inr (by omega)),?_,l.read (.inr (by omega)),?_,l.read (.inr (by omega)),?_⟩
  · rw [eq]
    exact (d.load _ _ (by omega) (by unfold HexArea SpanAt; intros; omega)).trans (pairSaved e p).1
  · rw [eq]
    exact (d.load _ _ (by omega) (by unfold HexArea SpanAt; intros; omega)).trans (pairSaved e p).2
  · intro v yes
    refine ⟨l.read (.inr (by omega)),?_⟩
    rw [eq,← p.dest]
    exact finalValue h ok yes

theorem pairLayout (e : StringSite s raw) : PairLayout s raw := by
  have := e.room.1
  have := e.room.2
  have := e.lower
  have := e.upper
  refine ⟨⟨savedLayout e.room e.mem e.target stringFound,by omega,
    fun w => stringView e w⟩,by omega,?_,fun p => pairNested e p,fun p _ eq => pairRestore e p eq⟩
  intro k out t w
  have l := (stringInv e w).mem e
  have ax := e.save (v := 68) (by decide)
  have si := e.save (v := 64) (by decide)
  have di := e.save (v := 56) (by decide)
  have call := e.callSP
  exact ⟨l.write (.inr (by omega)),l.write (.inr (by omega)),
    l.write (.inr (by omega)),l.write (.inr (by omega))⟩

end JobChannel.HTTPS.Agent.ToolsShared
