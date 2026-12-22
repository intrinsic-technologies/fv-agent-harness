import Harness.Proofs.RamfsUnlink

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace RamfsMut
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

open Code
variable {v : View}

variable {slot : Fin 16} {m m' : Ram} {i : Slot}

theorem refsApart {i j : Slot} (ne : i ≠ j) :
    (node i).toNat + 8296 ≤ (node j).toNat ∨ (node j).toNat + 8296 ≤ (node i).toNat := by
  have neq : i.val ≠ j.val := fun e => ne (Fin.ext e)
  rw [node_val,node_val]; omega

theorem Freed.refs (h : Freed m m' i) (bd : ∀ a < 2048, (block m i a).toNat ≤ 2^24)
    (x : Slot) : field m' x 32 = field m x 32 := by
  obtain ⟨t,walk,rfl⟩ := h
  have dis : x = i ∨ (node i).toNat + 8296 ≤ (node x).toNat ∨
      (node x).toNat + 8296 ≤ (node i).toNat := by
    by_cases e : x = i
    · exact .inl e
    exact .inr (refsApart (Ne.symm e))
  have := node_val i; have := i.isLt; have := node_val x; have := x.isLt
  have := field_val x 32 (by decide)
  have step : field t x 32 = field m x 32 := by
    generalize 2048 = n at walk
    induction walk with
    | begin => rfl
    | @next f j w lt ih =>
      unfold freeCell; dsimp only
      by_cases zero : block f i j = 0
      · rw [ite_eq_left zero]; exact ih
      rw [ite_eq_right zero]
      have := bitPtrVal zero (w.bound bd lt)
      have := w.bound bd lt
      have := bpVal i j lt
      unfold field at ih ⊢
      rw [awayLoad (by omega) (by omega) (by rcases dis with rfl|_ <;> omega),
        awayLoad (by omega) (by omega) (by omega)]
      exact ih
  have := field_val i 8 (by decide); have := field_val i 16 (by decide); have := field_val i 40 (by decide)
  unfold field erased
  rw [awayLoad (by omega) (by omega) (by rcases dis with rfl|_ <;> omega),
    awayLoad (by omega) (by omega) (by rcases dis with rfl|_ <;> omega),
    awayLoad (by omega) (by omega) (by rcases dis with rfl|_ <;> omega),
    awayLoad (by omega) (by omega) (by rcases dis with rfl|_ <;> omega)]
  exact step

theorem chdirBounds (bd : BlockBounds m) (s : Fin 16) (i old : Slot) :
    ∀ j < 2048, (block (chdirEdit m s i old) old j).toNat ≤ 2^24 := by
  intro j hj
  have := i.isLt; have := old.isLt; have := node_val i; have := node_val old
  have := field_val i 32 (by decide); have := field_val old 32 (by decide)
  have := bpVal old j hj; have := cwdAddr s
  change (memLoad _ (blockPtr old j) 32).toNat ≤ _
  unfold chdirEdit setDir incRefs
  rw [awayLoad (by omega) (by omega) (by omega),awayLoad (by omega) (by omega) (by omega),
    awayLoad (by omega) (by omega) (by
      by_cases eq : old = i
      · subst i; omega
      have := refsApart eq; omega)]
  exact bd old j hj

theorem chdirEffect {t w : Ram} {old : Slot} (same : Agrees m t) (prev : cwdVal t slot = ix old)
    (bd : BlockBounds m) (h : Wipe (chdirEdit t slot i old) w old) (eq : Agrees w m') :
    ChangedDir m slot m' := by
  have bounds := chdirBounds (same.bounds bd) slot i old
  have := i.isLt; have := old.isLt; have := node_val i; have := node_val old
  have := field_val i 32 (by decide); have := field_val old 32 (by decide)
  have addr := cwdAddr slot
  let a := chdirEdit t slot i old
  have ce : cwdVal w slot = cwdVal a slot := by
    rcases h with ⟨_,rfl⟩|⟨_,h⟩
    · rfl
    exact (h.high bounds).2.1.load _ 32 addr.1 addr.2 (by decide)
  have re (x : Slot) : field w x 32 = field a x 32 := by
    rcases h with ⟨_,rfl⟩|⟨_,h⟩
    · rfl
    exact h.refs bounds x
  refine ⟨i,old,(same.cwdEq slot).symm.trans prev,?_,?_,?_,t,w,same,h,eq⟩
  · rw [eq.cwdEq,ce]
    unfold cwdVal a chdirEdit setDir
    rw [awayLoad (by omega) (by omega) (by omega)]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  · rw [eq.refs old 32 (by decide),re,←same.refs old 32 (by decide)]
    unfold field a chdirEdit
    rw [memLoad_memStore _ _ (by decide) (by decide)]
    unfold field setDir incRefs
    rw [awayLoad (by omega) (by omega) (by omega)]
    by_cases e : old = i
    · subst old; rw [ite_eq_left rfl,memLoad_memStore _ _ (by decide) (by decide)]; rfl
    have := refsApart e
    rw [ite_eq_right e,awayLoad (by omega) (by omega) (by omega)]
  · intro ne; have := refsApart ne
    rw [eq.refs i 32 (by decide),re,←same.refs i 32 (by decide)]
    unfold field a chdirEdit setDir incRefs
    rw [awayLoad (by omega) (by omega) (by omega),awayLoad (by omega) (by omega) (by omega)]
    exact memLoad_memStore _ _ (by decide) (by decide) _

theorem cwdWrite (s : Mutating r k l root sp slot true v) (room : Room (r.state k).cpu.external sp) :
    WritableBytes v (cwdPtr slot) 4 (locked (arena sp (cwdPart slot true))) := by
  have addr := cwdAddr slot
  apply areaWrite (s.area room.tables addr.1 (by omega)) rfl
  intro j hj
  have := Pipes.small_add (a := cwdPtr slot) (i := j) (by omega)
  exact .inr (.inr ⟨rfl,by change (cwdPtr slot).toNat ≤ _; omega,by change _ < (cwdPtr slot).toNat+4; omega⟩)

theorem chdirApply (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot true v) (pc : v.pc = 0x204db7)
    (ptr : v.g 4 = down sp 24) (saved : frameChdir r k sp ret v.ram)
    (r12 : v.g 12 = reg (stage r k) 12)
    (r13 : v.g 13 = reg (stage r k) 13)
    (r14 : v.g 14 = reg (stage r k) 14)
    (r15 : v.g 15 = reg (stage r k) 15)
    (same : Agrees (r.state k).cpu.external v.ram) (bd : BlockBounds (r.state k).cpu.external)
    (valid : (cwdVal (r.state k).cpu.external slot).toNat < 256)
    (i : Slot) (dx : v.g 2 = stride i) (cx : v.g 1 = num i.val) (bx : v.g 3 = Roles.procAddr slot) :
    Mutation r k root ret sp slot true (ChangedDir (r.state k).cpu.external slot) := by
  have vr := s.room room
  have s := s.castReg 2 (stride i) dx
  have s := s.castReg 1 (num i.val) cx
  have s := s.castReg 3 (Roles.procAddr slot) bx
  obtain ⟨old,prev⟩ := asSlot (x := cwdVal v.ram slot) (by rw [same.cwdEq]; exact valid)
  have s := s.next o i204db7 pc (s.proc room slot 724 (by decide))
  have s := s.castReg 6 (num old.val) ((congrArg (BitVec.setWidth 64) prev).trans (ix_ext old))
  have s := s.next o i204dbd rfl (writeAt s room i 32 4 (by decide))
  have s := s.castRam (incRefs v.ram i)
    (congrArg (fun a => memStore v.ram a (memLoad v.ram a 32 + 1)) (stride_field i 32 (by decide)))
  have s := s.next o i204dc3 rfl (cwdWrite s room)
  have s := s.castRam (setDir v.ram slot i)
    (congrArg (fun x => memStore (incRefs v.ram i) (cwdPtr slot) x) (idx32 i))
  have s := s.next o i204dc9 rfl trivial
  have s := s.castReg 0 (stride old) rfl
  have s := s.next o i204dd0 rfl (readAt s room old 32 4 (by decide))
  let t := setDir v.ram slot i
  have s := s.castReg 1 ((field t old 32).setWidth 64)
    (congrArg (fun a => (memLoad t a 32).setWidth 64) (stride_field old 32 (by decide)))
  have s := s.next o i204dd6 rfl trivial
  have s := s.next o i204dd8 rfl (writeAt s room old 32 4 (by decide))
  let u := chdirEdit v.ram slot i old
  have s := s.castRam u (by
    change memStore t (stride old + 0x222b00)
      (((((field t old 32).setWidth 64).setWidth 32 - 1).setWidth 64).setWidth 32) = _
    rw [lo_of_setWidth64,lo_of_setWidth64,
      show stride old + 0x222b00 = node old + num 32 from stride_field old 32 (by decide)]; rfl)
  have bounds := chdirBounds (same.bounds bd) slot i old
  have effect {w : Ram} (h : Wipe u w old) (m' : Ram) (eq : Agrees w m') :
      ChangedDir (r.state k).cpu.external slot m' := chdirEffect same prev bd h eq
  have fr : frameChdir r k sp ret u := by
    have := field_val i 32 (by decide); have := field_val old 32 (by decide)
    have := cwdAddr slot; have := i.isLt; have := old.isLt
    apply smallSaved vr saved
    unfold u chdirEdit setDir incRefs
    exact ((sameArea.store (by omega) (by omega)).trans
      (sameArea.store (by omega) (by omega))).trans (sameArea.store (by omega) (by omega))
  have dec : field u old 32 = field t old 32 - 1 :=
    memLoad_memStore _ _ (by decide) (by decide) _
  have s := s.castReg 1 ((field u old 32).setWidth 64) (by
    change (((field t old 32).setWidth 64).setWidth 32 - 1).setWidth 64 = _
    rw [lo_of_setWidth64,dec])
  have s := s.next o i204dde rfl trivial
  have s := s.next o i204de1 rfl rfl
  have branch := s.branch (if old.val = 0 then 0x204e6a else 0x204de7) (by
    change (if (num old.val &&& num old.val == 0) then 0x204e6a else 0x204de7) = _
    rw [indexIsZero]; simp only [decide_eq_true_eq])
  by_cases z : old.val = 0
  · exact chdirCommit o room low s (branch.trans (ite_eq_left z)) ptr fr r12 r13 r14 r15 (effect (.inl ⟨fun h => h.1 z,rfl⟩))
  have pc := branch.trans (ite_eq_right z)
  have s := s.next o i204de7 pc trivial
  have s := s.castReg 2 (node old) (startAddr old)
  have s := s.next o i204dee rfl (by change Readable _ (node old + 0) 8; rw [plusZero]; simpa only [show num 0 = 0 by rfl,plusZero] using s.readNode room old 0 8 (by decide))
  have s := s.next o i204df2 rfl rfl
  have branch := s.branch (if ident u old = 0 then 0x204e6a else 0x204df4) (by
    change (if condHolds 4 (cmpSpec (memLoad u (node old + 0) 64) (0#64)) then 0x204e6a else 0x204df4) = _
    rw [identIsZero]; simp only [decide_eq_true_eq])
  by_cases dead : ident u old = 0
  · exact chdirCommit o room low s (branch.trans (ite_eq_left dead)) ptr fr r12 r13 r14 r15 (effect (.inl ⟨fun h => h.2.1 dead,rfl⟩))
  have pc := branch.trans (ite_eq_right dead)
  have s := s.next o i204df4 pc (readAt s room old 28 4 (by decide))
  have s := s.next o i204dfa rfl rfl
  have flag : ((((field u old 32).setWidth 64).setWidth 32 ||| memLoad u (stride old + 0x222afc) 32) == 0) =
      decide (field u old 28 = 0 ∧ field u old 32 = 0) := by
    rw [lo_of_setWidth64,show stride old + 0x222afc = node old + num 28 from stride_field old 28 (by decide)]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq]
    exact BitVec.or_eq_zero_iff.trans and_comm
  have branch := s.branch (if field u old 28 = 0 ∧ field u old 32 = 0 then 0x204dfc else 0x204e6a) (by
    change (if !((((field u old 32).setWidth 64).setWidth 32 ||| memLoad u (stride old + 0x222afc) 32) == 0) then 0x204e6a else 0x204dfc) = _
    rw [flag]; by_cases h : field u old 28 = 0 ∧ field u old 32 = 0
    · rw [decide_eq_true h,ite_eq_left h]; rfl
    rw [decide_eq_false h,ite_eq_right h]; rfl)
  by_cases both : field u old 28 = 0 ∧ field u old 32 = 0
  case neg =>
    exact chdirCommit o room low s (branch.trans (ite_eq_right both)) ptr fr r12 r13 r14 r15 (effect (.inl ⟨fun h => both h.2.2,rfl⟩))
  have pc := branch.trans (ite_eq_left both)
  obtain ⟨_,w,t,exit,freed,r4,a,b,c,d⟩ := chdirFree (i := old) o room s pc rfl rfl bounds
  have st := (freed.high bounds).1
  exact chdirCommit o room low t exit (r4.trans ptr) (smallSaved (s.room room) fr st)
    (a.trans r12) (b.trans r13) (c.trans r14) (d.trans r15) (effect (.inr ⟨⟨z,dead,both⟩,freed⟩))

theorem chdirAfterResolve (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot true v) (pc : v.pc = 0x204d4a)
    (ptr : v.g 4 = down sp 24) (saved : frameChdir r k sp ret v.ram)
    (r12 : v.g 12 = reg (stage r k) 12)
    (r13 : v.g 13 = reg (stage r k) 13)
    (r14 : v.g 14 = reg (stage r k) 14)
    (r15 : v.g 15 = reg (stage r k) 15)
    (same : Agrees (r.state k).cpu.external v.ram) (bd : BlockBounds (r.state k).cpu.external)
    (valid : (cwdVal (r.state k).cpu.external slot).toNat < 256)
    (bx : v.g 3 = Roles.procAddr slot) (bp : v.g 5 = down sp 8)
    (raw : RawResult v.ram sp 24 20 0x629400 (v.g 0)) :
    Mutation r k root ret sp slot true (ChangedDir (r.state k).cpu.external slot) := by
  have s := s.next o i204d4a pc trivial
  have s := s.next o i204d4d rfl rfl
  have test := zeroPC (v.g 0) 0x204d5e 0x204d4f
  by_cases ok : v.g 0 = 0
  case neg =>
    exact chdirReject o room low s (test.trans (ite_eq_right ok)) ptr saved r12 r13 r14 r15 _ rfl
      (raw.1.resolve_left ok)
  obtain ⟨par,tgt,_⟩ := raw.2 ok
  have s := s.castReg 5 (down sp 8) bp
  have s := s.castReg 3 (Roles.procAddr slot) bx
  let x := memLoad v.ram (down sp 20) 32
  have s := s.next o i204d5e (test.trans (ite_eq_left ok)) (by change Readable _ (down sp 8 + (-num 12)) 4; rw [localDisp]; exact (s.room room).read 20 4 (by decide) (by decide))
  have s := s.castReg 1 (x.setWidth 64) (by change (memLoad v.ram (down sp 8 + (-num 12)) 32).setWidth 64 = _; rw [localDisp])
  have s := s.next o i204d61 rfl trivial
  have s := s.next o i204d66 rfl trivial
  have s := s.next o i204d69 rfl rfl
  have choice := indexPC x 0x204e3b 0x204d6f
  by_cases miss : x = 0xffffffff
  · have a := s.next o i204e3b (choice.trans (ite_eq_left miss)) trivial
    have b := a.next o i204e42 rfl trivial
    exact chdirReject o room low b rfl ptr saved r12 r13 r14 r15 enoent rfl (by decide)
  obtain ⟨i,eq⟩ := asSlot (tgt.resolve_left miss)
  have s := s.castReg 1 (num i.val) ((congrArg (BitVec.setWidth 64) eq).trans (ix_ext i))
  have s := s.next o i204d6f (choice.trans (ite_eq_right miss)) trivial
  have s := s.castReg 2 (stride i) rfl
  have s := s.next o i204d76 rfl trivial
  have s := s.next o i204d7b rfl (readAt s room i 16 4 (by decide))
  have s := s.next o i204d81 rfl trivial
  have s := s.next o i204d88 rfl trivial
  obtain ⟨s,h⟩ := s.fork o i204d8e rfl rfl 0x204d4f 0x204d90 true (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact chdirReject o room low s pc ptr saved r12 r13 r14 r15 enotdir rfl (by decide)
  have s := s.next o i204d90 pc (readAt s room i 20 4 (by decide))
  have s := s.next o i204d96 rfl (readAt s room i 16 4 (by decide))
  have s := s.next o i204d9c rfl trivial
  have s := s.next o i204d9e rfl trivial
  have s := s.next o i204da1 rfl (s.proc room slot 700 (by decide))
  have s := s.next o i204da7 rfl rfl
  have s := s.next o i204daa rfl trivial
  have s := s.next o i204db1 rfl trivial
  obtain ⟨s,h⟩ := s.fork o i204db5 rfl rfl 0x204d4f 0x204db7 false (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact chdirReject o room low s pc ptr saved r12 r13 r14 r15 eacces rfl (by decide)
  exact chdirApply o room low s pc ptr saved r12 r13 r14 r15 same bd valid i rfl rfl rfl

theorem sys_chdir (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x204d20 sp ret) (map : Direct.Mapped r k root)
    (slot : Fin 16) (di : reg (stage r k) 7 = Roles.procAddr slot)
    (cb : ResolveABI r root) (bd : BlockBounds (r.state k).cpu.external)
    (valid : (cwdVal (r.state k).cpu.external slot).toNat < 256) :
    Mutation r k root ret sp slot true (ChangedDir (r.state k).cpu.external slot) := by
  by_cases no : Deny r k
  · exact mutDenied (sys_chdir_denied o entry.reach entry.ptr
      ⟨by rw [←down_zero sp]; exact room.cell 0 (by decide),entry.val⟩ entry.low (capabilityRead room di) no)
  obtain ⟨_,s,ptr,saved,eq,raw,r12,r13,r14,r15,bx,bp⟩ :=
    chdirResolve o room entry map slot di no cb (cwdPart slot true)
  exact chdirAfterResolve o room entry.low s rfl ptr saved r12 r13 r14 r15 eq bd valid bx bp raw

end RamfsMut
end JobChannel.HTTPS.Agent.Low
