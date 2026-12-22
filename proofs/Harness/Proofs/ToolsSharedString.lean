import Harness.Proofs.ToolsSharedHex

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

structure StringSite (s : CPU) (raw : Bytes) : Prop where
  mem : Loaded s.external
  room : Room s
  cursor : (gpr s 7).toNat = (stackPtr s).toNat + 336
  top : (gpr s 7).toNat + 16 ≤ 0x103ff0000
  dst : (gpr s 6).toNat = 0x10000c0c0 ∨ (gpr s 6).toNat = 0x100030210
  input : Resident s.external (startPtr s) raw
  lower : 0x10001c0d0 ≤ (startPtr s).toNat
  upper : (startPtr s).toNat + raw.length ≤ 0x10002c0d0
  last : memLoad s.external (gpr s 7 + 8) 64 = inputPtr s raw.length
  target : (stackTop s).toNat < memoryLimit Mem

def StringArea (s : CPU) (j : Nat) :=
  ((stackPtr s).toNat ≤ j+104 ∧ j+48 < (stackPtr s).toNat) ∨
  SpanAt (gpr s 7) 8 j ∨ SpanAt (gpr s 6) 65537 j

structure StrInv (s : CPU) (k : Nat) (out : Bytes) (m : Mem) : Prop where
  writes : Changed (savedMemory s 6) m (StringArea s)
  cur : memLoad m (gpr s 7) 64 = inputPtr s k
  output : Resident m (gpr s 6) out
  bound : out.length ≤ 65537

theorem StrInv.mem (e : StringSite s raw) (h : StrInv s k out m) : Loaded m :=
  h.writes.live ((changeSaved e.room 6 (by decide)).live e.mem)

theorem StrInv.all (e : StringSite s raw) (h : StrInv s k out m) :
    Changed s.external m (fun j => Spills s 6 j ∨ StringArea s j) :=
  ((changeSaved e.room 6 (by decide)).widen fun _ => Or.inl).trans (h.writes.widen fun _ => Or.inr)

theorem StrInv.slot (h : StrInv s k out m) (e : StringSite s raw)
    {n : Nat} (v : BitVec n)
    (lo : (stackPtr s).toNat ≤ x.toNat+104)
    (hi : x.toNat+n/8+48 ≤ (stackPtr s).toNat) :
    StrInv s k out (memStore m x v) := by
  have := e.cursor
  have := e.dst
  have l := e.room.1
  have u := e.top
  have := h.bound
  have d := change m x v (by omega)
  exact ⟨h.writes.trans (d.widen (by unfold StringArea SpanAt; intros; omega)),
    (d.load _ _ (by omega) (by unfold SpanAt; intros; omega)).trans h.cur,
    d.bytes h.output (by omega) (by unfold SpanAt; intros; omega),h.bound⟩

theorem StrInv.consume (h : StrInv s k out m) (e : StringSite s raw) :
    StrInv s (k+1) out (memStore m (gpr s 7) (inputPtr s (k+1))) := by
  have := e.cursor
  have := e.dst
  have l := e.room.1
  have u := e.top
  have := h.bound
  have d := change m (gpr s 7) (inputPtr s (k+1)) (by omega)
  exact ⟨h.writes.trans (d.widen fun _ => Or.inr ∘ Or.inl),
    (h.mem e).self _ _ (.inr (by omega)) (by decide) (by decide),
    d.bytes h.output (by omega) (by unfold SpanAt; intros; omega),h.bound⟩

theorem StrInv.emit (h : StrInv s k out m) (e : StringSite s raw) (len : out.length ≤ raw.length)
    (b : UInt8) :
    StrInv s k (out ++ [b]) (memStore m (gpr s 6 + BitVec.ofNat 64 out.length) b.toBitVec) := by
  have := e.cursor
  have := e.dst
  have l := e.room.1
  have u := e.top
  have := e.lower
  have := e.upper
  have addr := bump_nat (gpr s 6) out.length (by omega)
  have d := change m (bump (gpr s 6) out.length) b.toBitVec (by omega)
  exact ⟨h.writes.trans (d.widen (by unfold StringArea SpanAt; intros; omega)),
    (d.load _ _ (by omega) (by unfold SpanAt; intros; omega)).trans h.cur,
    (h.mem e).snoc h.output (.inl (by omega)) (by omega),
    by rw [List.length_append,List.length_singleton]; omega⟩

theorem StringSite.callSP (e : StringSite s raw) :
    (slotSP s 6 - 0x28 - 8).toNat = (stackPtr s).toNat - 96 := by
  have := e.room.sp 6 (by decide)
  have := e.room.1
  have small : (0x28 : Word).toNat = 40 := rfl
  have eight : (8 : Word).toNat = 8 := rfl
  have a : (slotSP s 6 - 0x28).toNat = (stackPtr s).toNat - 88 := by
    rw [sub_nat (by omega)]; omega
  rw [sub_nat (by omega)]; omega

theorem StringSite.save (e : StringSite s raw) {v : Nat} (le : v ≤ 68) :
    (slotSP s 1 + -BitVec.ofNat 64 v).toNat = (stackPtr s).toNat-8-v := by
  have eq := e.room.sp 1 (by decide)
  have := e.room.1
  rw [← BitVec.sub_eq_add_neg,sub_nat (by rw [BitVec.toNat_ofNat]; omega),eq,BitVec.toNat_ofNat]
  omega

theorem StringSite.hex (e : StringSite s raw)
    (sp : stackPtr a = slotSP s 6 - 0x28 - 8)
    (src : gpr a 7 = gpr s 7) (dest : gpr a 6 = slotSP s 1 + (-44#64)) :
    HexSite a := by
  have := e.cursor
  have := e.room.1
  have := e.top
  have eq := e.callSP
  have offset := e.save (v := 44) (by decide)
  constructor <;> simp only [sp,src,dest] <;> omega

theorem input_add (s : CPU) (i j : Nat) :
    inputPtr s (i+j) = inputPtr s i + BitVec.ofNat 64 j :=
  bump_add _ _ _

theorem StrInv.nested (h : StrInv s k out m) (e : StringSite s raw)
    (sp : stackPtr a = slotSP s 6 - 0x28 - 8)
    (src : gpr a 7 = gpr s 7) (dest : gpr a 6 = slotSP s 1 + (-44#64))
    (eq : a.external = m) :
    StrInv s (k + (xs.length - (hex4 xs).rest.length)) out (finalHexMemory a xs) := by
  subst m
  have site := e.hex sp src dest
  have call := e.callSP
  rw [← sp] at call
  have push := site.push
  have offset := site.dest
  have := e.cursor
  have := e.room.1
  have := e.top
  have := e.dst
  have := h.bound
  have d := finalChange site xs
  refine ⟨h.writes.trans (d.widen ?_),?_,d.bytes h.output (by omega) ?_,h.bound⟩
  · unfold HexArea StringArea SpanAt
    rw [src]
    intros; omega
  · rw [← src,finalCur site (h.mem e),input_add,inputPtr,startPtr,src,h.cur]
  · unfold HexArea SpanAt
    rw [src]
    intros; omega

theorem stringInv (e : StringSite s raw) (w : StringWrites s raw k out m) :
    StrInv s k out m := by
  induction w with
  | start =>
    have := e.cursor
    have := e.top
    have := e.room.1
    refine ⟨.refl,?_,Resident.nil,by decide⟩
    simp only [inputPtr,BitVec.ofNat_eq_ofNat,BitVec.add_zero,startPtr]
    exact (changeSaved e.room 6 (by decide)).load (gpr s 7) 64 (by omega)
      (by unfold Spills; intros; omega)
  | consume _ _ ih => exact ih.consume e
  | emit _ len b ih => exact ih.emit e len b
  | saveAx _ v ih =>
    have := e.room.1
    have eq := e.save (v := 68) (by decide)
    exact ih.slot e v (by omega) (by omega)
  | saveOut _ ih =>
    have := e.room.1
    have eq := e.save (v := 64) (by decide)
    exact ih.slot e _ (by omega) (by omega)
  | saveIn _ ih =>
    have := e.room.1
    have eq := e.save (v := 56) (by decide)
    exact ih.slot e _ (by omega) (by omega)
  | nested _ a xs _ _ sp _ src dest eq ih =>
    have := e.room.1
    have call := e.callSP
    exact (ih.slot e (pcAt 0xcfe) (by omega) (by omega)).nested e sp src dest eq

theorem StrInv.input (h : StrInv s k out m) (e : StringSite s raw) :
    Resident m (startPtr s) raw := by
  have := e.cursor
  have := e.dst
  have := e.room.1
  have := e.lower
  have := e.upper
  exact (h.all e).bytes e.input (by omega) (by unfold Spills StringArea SpanAt; intros; omega)

theorem StrInv.limit (h : StrInv s k out m) (e : StringSite s raw) :
    memLoad m (gpr s 7 + 8) 64 = inputPtr s raw.length := by
  have := e.cursor
  have := e.dst
  have := e.room.1
  have := e.top
  have plus : (gpr s 7 + 8).toNat = (gpr s 7).toNat+8 := bump_nat _ 8 (by omega)
  exact ((h.all e).load _ _ (by omega) (by unfold Spills StringArea SpanAt; intros; omega)).trans e.last

theorem stringView (e : StringSite s raw) (w : StringWrites s raw k out t.external) :
    StringView s t raw k out := by
  have h := stringInv e w
  have l := h.mem e
  have := e.cursor
  have := e.dst
  have := e.room.1
  have := e.top
  have := e.lower
  have := e.upper
  have plus : (gpr s 7 + 8).toNat = (gpr s 7).toNat+8 := bump_nat _ 8 (by omega)
  refine ⟨l.code stringFound,l.read (.inr (by omega)),h.cur,l.write (.inr (by omega)),
    l.read (.inr (by omega)),h.limit e,?_,l.atSpace,?_,?_,restore e.room e.mem e.target h.writes ?_⟩
  · intro j b atJ
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp atJ
    have nat : (inputPtr s j).toNat = (startPtr s).toNat+j := bump_nat _ _ (by omega)
    exact ⟨l.read (.inl (by omega)),resident8 (h.input e) j lt⟩
  · intro le
    have nat := bump_nat (gpr s 6) out.length (by omega)
    unfold bump at nat
    exact l.write (.inl (by omega))
  · intro j b atJ
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp atJ
    exact resident8 h.output j lt
  · unfold StringArea SpanAt; intros; omega

end JobChannel.HTTPS.Agent.ToolsShared
