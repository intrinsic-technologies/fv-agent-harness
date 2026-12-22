import Harness.Proofs.ToolsSharedLib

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

structure PathSite (s : CPU) (raw : Bytes) (root : Bool) : Prop where
  mem : Loaded s.external
  low : 0x103ef0200 ≤ (stackPtr s).toNat
  high : (stackPtr s).toNat + 384 ≤ 0x103ff0000
  frame : (gpr s 5).toNat = (stackPtr s).toNat + 384
  dst : (gpr s 0).toNat = 0x10002c0d0 ∨ (gpr s 0).toNat = 0x100040220
  temp : Resident s.external tempPtr (raw ++ [0])
  bytes : raw.length ≤ 65536
  clean : 0 ∉ raw
  tag : (memLoad s.external (gpr s 5 + (-60#64)) 32 == 0) = root

theorem PathSite.off (p : PathSite s raw root) {v : Nat} (h : v ≤ 384) :
    (gpr s 5 + -BitVec.ofNat 64 v).toNat = (stackPtr s).toNat + (384 - v) := by
  have := p.frame
  rw [← BitVec.sub_eq_add_neg,sub_nat (by rw [BitVec.toNat_ofNat]; omega),BitVec.toNat_ofNat]
  omega

theorem PathSite.scr (p : PathSite s raw root) : scratch s = stackPtr s := by
  apply BitVec.eq_of_toNat_eq
  exact (p.off (v := 384) (by decide)).trans (Nat.add_zero _)

theorem PathSite.room (p : PathSite s raw root) : Room s := by
  have := p.low
  have := p.high
  unfold Room
  omega

theorem PathSite.child (p : PathSite s raw root) (f : SubFrame s a m k) : Room a := by
  have := p.low
  have := p.high
  have := p.room.push
  unfold Room
  rw [f.sp]; omega

theorem PathSite.returned (p : PathSite s raw root) (l : Loaded m)
    (f : SubFrame s a m k) : stackTop a = pcAt k := by
  have := p.low
  have := p.high
  have := p.room.push
  change memLoad a.external (stackPtr a) 64 = _
  rw [f.sp,f.mem]
  exact l.self _ _ (.inr (by omega)) (by decide) (by decide)

theorem PathSite.enter (p : PathSite s raw root) (f : SubFrame s a m k) :
    Changed m a.external (SpanAt (pushAddr s) 8) := by
  have := p.low
  have := p.high
  have := p.room.push
  rw [f.mem]
  exact change _ _ _ (by omega)

theorem PathSite.call (p : PathSite s raw root) (f : SubFrame s a m k) :
    Changed m (libSpill a) (fun j => (stackPtr s).toNat ≤ j+16 ∧ j < (stackPtr s).toNat) := by
  have := p.low
  have := p.room.push
  have := (p.child f).push
  have sp := congrArg BitVec.toNat f.sp
  exact ((p.enter f).widen (by unfold SpanAt; intros; omega)).trans
    ((spill (p.child f)).widen (by unfold SpanAt; intros; omega))

def PathArea (s : CPU) (j : Nat) :=
  ((stackPtr s).toNat ≤ j+16 ∧ j < (stackPtr s).toNat+262) ∨
  ((stackPtr s).toNat + 304 ≤ j ∧ j < (stackPtr s).toNat+320)

structure PathInv (s : CPU) (buf : Bytes) (m : Mem) : Prop where
  writes : Changed (pathSave s) m (PathArea s)
  data : Resident m (scratch s) buf
  size : buf.length ≤ 262

theorem PathSite.begin (p : PathSite s raw root) :
    Changed s.external (pathSave s) (SpanAt (gpr s 5 + (-88#64)) 8) := by
  have := p.off (v := 88) (by decide)
  have := p.low
  have := p.high
  exact change _ _ _ (by omega)

theorem PathInv.mem (i : PathInv s buf m) (p : PathSite s raw root) : Loaded m :=
  i.writes.live (p.begin.live p.mem)

theorem PathInv.all (i : PathInv s buf m) (p : PathSite s raw root) :
    Changed s.external m (fun j => (stackPtr s).toNat ≤ j+16 ∧ j < (stackPtr s).toNat+320) := by
  have := p.off (v := 88) (by decide)
  exact (p.begin.widen (by unfold SpanAt; intros; omega)).trans
    (i.writes.widen (by unfold PathArea; intros; omega))

theorem PathInv.call (i : PathInv s buf m) (p : PathSite s raw root) (f : SubFrame s a m k) :
    PathInv s buf (libSpill a) := by
  have := p.high
  have := congrArg BitVec.toNat p.scr
  have := i.size
  have d := p.call f
  exact ⟨i.writes.trans (d.widen (by unfold PathArea; intros; omega)),
    d.bytes i.data (by omega) (by intros; omega),i.size⟩

theorem PathSite.onStack (p : PathSite s raw root) (f : SubFrame s a m k)
    (lower : (stackPtr s).toNat ≤ (gpr a 7).toNat)
    (upper : (gpr a 7).toNat+n ≤ (stackPtr s).toNat+262) : Dest a n := by
  have := p.low
  have := p.high
  have := p.room.push
  have := congrArg BitVec.toNat f.sp
  exact ⟨.inr (by omega),by omega,by omega⟩

theorem PathSite.onHeap (p : PathSite s raw root) (f : SubFrame s a m k)
    (dst : gpr a 7 = gpr s 0) (size : n ≤ 256) : Dest a n := by
  have := p.low
  have := p.dst
  have ptr := congrArg BitVec.toNat dst
  have := p.room.push
  have := congrArg BitVec.toNat f.sp
  exact ⟨.inl (by omega),by omega,by omega⟩

theorem wordStore (l : Loaded m) (h : Area x 4) :
    Resident (memStore m x (0x726f772f#32)) x [47,119,111,114] := by
  intro i hi
  have bound : i < 4 := hi
  have d := memStore_read_self m x (0x726f772f#32) (by decide) (l.area _ _ h) (area_low h) i bound
  exact d.trans (congrArg some ((show ∀ j : Fin 4,
    storedByte (0x726f772f#32) j.val = ([47,119,111,114] : Bytes)[j.val] by decide) ⟨i,bound⟩))

theorem pathInv (p : PathSite s raw root) (w : PathWrites s raw buf m) : PathInv s buf m := by
  have low := p.low
  have high := p.high
  have scr := congrArg BitVec.toNat p.scr
  induction w with
  | start => exact ⟨.refl,Resident.nil,by decide⟩
  | frame _ f ih => exact ih.call p f
  | clear _ f dst ih =>
    have ptr := congrArg BitVec.toNat dst
    have d := p.onStack (n := (List.replicate 262 (0 : UInt8)).length) f
      (by omega) (by rw [List.length_replicate]; omega)
    have ch := prefixChange d 262 (by simp)
    exact ⟨(ih.call p f).writes.trans (ch.widen (by unfold SpanAt PathArea; intros; omega)),
      Resident.nil,by decide⟩
  | word _ ih =>
    refine ⟨ih.writes.trans ?_,wordStore (ih.mem p) (.inr (by omega)),by decide⟩
    exact (change _ _ _ (by omega)).widen (by unfold SpanAt PathArea; intros; omega)
  | letter _ ih =>
    have eq : gpr s 5 + (-380#64) = bump (scratch s) 4 := by
      rw [scratch,bump,BitVec.add_assoc]; rfl
    rw [eq]
    have addr := bump_nat (scratch s) 4 (by omega)
    have slot : Area (scratch s) (4+1) := .inr (by omega)
    have after := (ih.mem p).snoc (b := 107) ih.data slot (by omega)
    have len : ([47,119,111,114] : Bytes).length = 4 := rfl
    rw [len] at after
    refine ⟨ih.writes.trans ?_,after,by decide⟩
    exact (change _ _ _ (by omega)).widen (by unfold SpanAt PathArea; intros; omega)
  | save8 _ ih =>
    have := p.off (v := 80) (by decide)
    refine ⟨ih.writes.trans ?_,Resident.nil,by decide⟩
    exact (change _ _ _ (by omega)).widen (by unfold SpanAt PathArea; intros; omega)
  | save9 _ ih =>
    have := p.off (v := 72) (by decide)
    refine ⟨ih.writes.trans ?_,Resident.nil,by decide⟩
    exact (change _ _ _ (by omega)).widen (by unfold SpanAt PathArea; intros; omega)
  | @slash _ bs _ len ih =>
    have addr := bump_nat (scratch s) bs.length (by omega)
    refine ⟨ih.writes.trans ?_,(ih.mem p).snoc (b := 47) ih.data (.inr (by omega)) (by omega),
      by rw [List.length_append,List.length_singleton]; omega⟩
    exact (change _ _ _ (by omega)).widen (by unfold SpanAt PathArea; intros; omega)
  | @append _ bs a part _ f dst _ len ih =>
    have addr := bump_nat (scratch s) bs.length (by omega)
    have ptr := congrArg BitVec.toNat dst
    have d := p.onStack (n := part.length) f (by omega) (by omega)
    have ch := prefixChange d part.length (Nat.le_refl _)
    have old := ih.call p f
    have new := fullBytes (p.child f) ((p.enter f).live (ih.mem p)) d
    rw [dst] at new
    exact ⟨old.writes.trans (ch.widen (by unfold SpanAt PathArea; intros; omega)),
      (ch.bytes old.data (by omega) (by unfold SpanAt; intros; omega)).append new,
      by rw [List.length_append]; omega⟩
  | truncate _ ih =>
    have len := ih.size
    rw [List.length_append] at len
    exact ⟨ih.writes,ih.data.head,by omega⟩

end JobChannel.HTTPS.Agent.ToolsShared
