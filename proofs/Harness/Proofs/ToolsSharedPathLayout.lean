import Harness.Proofs.ToolsSharedPath
import Harness.Proofs.ToolsSharedPair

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

variable {root : Bool} {part : Bytes}

theorem PathInv.temp (i : PathInv s buf m) (p : PathSite s raw root) :
    Resident m tempPtr (raw ++ [0]) := by
  have := p.low
  have := p.bytes
  have temp : tempPtr.toNat = 0x10000c0c0 := rfl
  apply (i.all p).bytes p.temp <;> rw [List.length_append,List.length_singleton] <;> intros <;> omega

theorem PathInv.input (i : PathInv s buf t.external) (p : PathSite s raw root) :
    CStringAt t tempPtr raw := by
  have := p.bytes
  have temp : tempPtr.toNat = 0x10000c0c0 := rfl
  exact ⟨(i.mem p).bytes (i.temp p) (.inl (by
    rw [List.length_append,List.length_singleton]; omega)),p.clean⟩

theorem PathInv.portion (i : PathInv s buf m) (p : PathSite s raw root) (src : InTemp raw x part) :
    Resident m x part ∧ 0x10000c0c0 ≤ x.toNat ∧ x.toNat+part.length ≤ 0x10001c0c0 := by
  obtain ⟨pre,tail,eq,rfl⟩ := src
  have h := (i.temp p).head
  have size := p.bytes
  rw [eq] at h size
  rw [List.length_append,List.length_append] at size
  have temp : tempPtr.toNat = 0x10000c0c0 := rfl
  exact ⟨h.head.tail,by rw [bump_nat _ _ (by omega)]; omega,by rw [bump_nat _ _ (by omega)]; omega⟩

theorem pathView (p : PathSite s raw root) (w : PathWrites s raw buf t.external) :
    PathView s t raw buf root := by
  have i := pathInv p w
  have l := i.mem p
  have sz := i.size
  have := p.low
  have := p.high
  have := congrArg BitVec.toNat p.scr
  have := p.room.push
  have letter := p.off (v := 380) (by decide)
  have save8 := p.off (v := 80) (by decide)
  have save9 := p.off (v := 72) (by decide)
  have dst := p.off (v := 88) (by decide)
  have tag := p.off (v := 60) (by decide)
  refine ⟨l.code toolArgsFound,i.input p,l.write (.inr (by omega)),
    l.bytes i.data (.inr (by omega)),l.write (.inr (by omega)),l.write (.inr (by omega)),
    fun _ => l.write (.inr (by rw [bump_nat _ _ (by omega)]; omega)),
    l.write (.inr (by omega)),l.write (.inr (by omega)),l.read (.inr (by omega)),?_,
    l.read (.inr (by omega)),?_⟩
  · rw [i.writes.load _ _ (by omega) (by unfold PathArea; intros; omega)]
    exact p.mem.self _ _ (.inr (by omega)) (by decide) (by decide)
  · rw [(i.all p).load _ _ (by omega) (by intros; omega)]
    exact p.tag

theorem pathFinish (p : PathSite s raw root) (w : PathWrites s raw buf m)
    (f : SubFrame s a m 0x97e) (dst : gpr a 7 = gpr s 0) (src : gpr a 6 = scratch s)
    (len : buf.length < 256) :
    CodeIn memcpyCode.code a ∧ WriteLayout memcpyCode a buf ∧ CopyInput a buf ∧
    ∀ t : CPU, t.external = writePrefix a buf buf.length →
      CodeIn toolArgsCode.code t ∧ DataWritable t (bump (gpr s 0) buf.length) 1 ∧
      ∀ u : CPU, u.external = memStore t.external (bump (gpr s 0) buf.length) (0#8) →
        CodeIn toolArgsCode.code u ∧ ByteSource u (gpr s 0) (buf ++ [0]) := by
  have i := pathInv p w
  have l := (p.enter f).live (i.mem p)
  have d := p.onHeap (n := buf.length) f dst (by omega)
  have := p.low
  have := p.high
  have := p.dst
  have := congrArg BitVec.toNat p.scr
  have bound := congrArg BitVec.toNat dst
  have fromAddr := congrArg BitVec.toNat src
  have eq := bump_nat (gpr s 0) buf.length (by omega)
  refine ⟨l.code memcpyFound,writeLayout (p.child f) l (by rw [p.returned (i.mem p) f]; decide)
    memcpyFound d,copyInput (p.child f) l d ?_ (.inr (by omega)) (by omega),?_⟩
  · rw [src]; exact (i.call p f).data
  intro t state
  have loaded : Loaded t.external := state.symm ▸ (prefixChange d buf.length (Nat.le_refl _)).live ((spill (p.child f)).live l)
  refine ⟨loaded.code toolArgsFound,loaded.write (.inl (by omega)),?_⟩
  intro u last
  have ch := change t.external (bump (gpr s 0) buf.length) (0#8) (by omega)
  have after : Loaded u.external := last.symm ▸ ch.live loaded
  refine ⟨after.code toolArgsFound,after.bytes ?_ (.inl (by
    rw [List.length_append,List.length_singleton]; omega))⟩
  have copy := fullBytes (p.child f) l d
  rw [dst,← state] at copy
  rw [last]
  exact loaded.snoc (b := 0) copy (.inl (by omega)) (by omega)

theorem pathLayout (p : PathSite s raw root) : PathLayout s raw root := by
  have := p.low
  have := p.high
  have := congrArg BitVec.toNat p.scr
  have := p.bytes
  have temp : tempPtr.toNat = 0x10000c0c0 := rfl
  have save := p.off (v := 88) (by decide)
  refine ⟨⟨p.mem.bytes p.temp (.inl (by rw [List.length_append,List.length_singleton]; omega)),
    p.clean⟩,by omega,p.mem.write (.inr (by omega)),fun w => pathView p w,
    ?_,?_,?_,?_,?_,fun w f dst src len => pathFinish p w f dst src len⟩
  · intro a m w f src
    have i := pathInv p w
    have l := (p.enter f).live (i.mem p)
    refine ⟨l.code strlenFound,libLayout (p.child f) l (by rw [p.returned (i.mem p) f]; decide)
      strlenFound,?_⟩
    intro t eq
    have h : PathInv s [] t.external := eq.symm ▸ i.call p f
    rw [src]; exact h.input p
  · intro a m w f dst
    have i := pathInv p w
    have l := (p.enter f).live (i.mem p)
    have ptr := congrArg BitVec.toNat dst
    refine ⟨l.code memsetFound,writeLayout (p.child f) l (by rw [p.returned (i.mem p) f]; decide)
      memsetFound (p.onStack f (by omega) ?_)⟩
    rw [List.length_replicate]; omega
  · intro a m part w f src _ work
    have i := pathInv p w
    have l := (p.enter f).live (i.mem p)
    refine ⟨l.code memcmpFound,libLayout (p.child f) l (by rw [p.returned (i.mem p) f]; decide)
      memcmpFound,?_⟩
    intro t eq
    have h : PathInv s [] t.external := eq.symm ▸ i.call p f
    obtain ⟨read,lo,hi⟩ := h.portion p src
    exact ⟨(h.mem p).bytes read (.inl (by omega)),by rw [work]; exact (h.mem p).work⟩
  · intro a m w f t eq
    have i := pathInv p (.save8 w)
    have b := pathInv p (.save9 (.save8 w))
    have l : Loaded t.external := eq.symm ▸ (b.call p f).mem p
    have x := p.off (v := 80) (by decide)
    have y := p.off (v := 72) (by decide)
    have d := p.call f
    refine ⟨l.read (.inr (by omega)),?_,l.read (.inr (by omega)),?_⟩
    · rw [eq,d.load _ _ (by omega) (by intros; omega),putAway _ _ _ _ _ (by omega)]
      exact ((pathInv p w).mem p).self _ _ (.inr (by omega)) (by decide) (by decide)
    · rw [eq,d.load _ _ (by omega) (by intros; omega)]
      exact (i.mem p).self _ _ (.inr (by omega)) (by decide) (by decide)
  · intro a m buf part w f dst src len
    have i := pathInv p w
    have l := (p.enter f).live (i.mem p)
    have ptr := congrArg BitVec.toNat dst
    have addr := bump_nat (scratch s) buf.length (by omega)
    have d := p.onStack (n := part.length) f (by omega) (by omega)
    obtain ⟨read,lo,hi⟩ := (i.call p f).portion p src
    exact ⟨l.code memcpyFound,writeLayout (p.child f) l (by rw [p.returned (i.mem p) f]; decide)
      memcpyFound d,copyInput (p.child f) l d read (.inl (by omega)) (by omega)⟩

theorem pathResult (p : PathSite s raw root) (w : PathOutput s raw buf m)
    (len : buf.length < 256) :
    Changed s.external m (fun j => (PathArea s j ∨ SpanAt (gpr s 5 + (-88#64)) 8 j) ∨
      SpanAt (gpr s 0) 256 j) ∧ Resident m (gpr s 0) (buf ++ [0]) := by
  obtain ⟨before,a,w,f,dst,_,_,rfl⟩ := w
  have i := pathInv p w
  have l := (p.enter f).live (i.mem p)
  have d := p.onHeap (n := buf.length) f dst (by omega)
  have ch := prefixChange d buf.length (Nat.le_refl _)
  have ptr := congrArg BitVec.toNat dst
  have := p.dst
  have eq := bump_nat (gpr s 0) buf.length (by omega)
  have zero := change (writePrefix a buf buf.length) (bump (gpr s 0) buf.length) (0#8) (by omega)
  have beforeZero := ch.live ((spill (p.child f)).live l)
  have copied := fullBytes (p.child f) l d
  rw [dst] at copied
  refine ⟨?_,beforeZero.snoc (b := 0) copied (.inl (by omega)) (by omega)⟩
  exact ((p.begin.widen fun _ a => Or.inl (Or.inr a)).trans
    ((i.call p f).writes.widen fun _ a => Or.inl (Or.inl a))).trans
    ((ch.widen (by unfold SpanAt; intros; omega)).trans
      (zero.widen (by unfold SpanAt; intros; omega)))

end JobChannel.HTTPS.Agent.ToolsShared
