import Harness.Proofs.RamfsChanges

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

def enotdir : Word := 0xffffffffffffffec

theorem unlinkApply (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x204a03)
    (ptr : v.g 4 = down sp 24) (saved : frameUnlink r k sp ret v.ram)
    (r12 : v.g 12 = reg (stage r k) 12)
    (r13 : v.g 13 = reg (stage r k) 13)
    (r14 : v.g 14 = reg (stage r k) 14)
    (r15 : v.g 15 = reg (stage r k) 15)
    (same : Agrees (r.state k).cpu.external v.ram) (bd : BlockBounds (r.state k).cpu.external)
    (i : Slot) (dx : v.g 2 = stride i) (cx : v.g 1 = num i.val) :
    Mutation r k root ret sp slot false (Unlinked (r.state k).cpu.external) := by
  have vr := s.room room
  have s := s.castReg 2 (stride i) dx
  have s := s.next o i204a03 pc (writeAt s room i 28 4 (by decide))
  let t := memStore v.ram (node i + num 28) (0#32)
  have s := s.castRam t (dropLinks v.ram i)
  unfold frameUnlink at saved
  have fr : frameUnlink r k sp ret t := saved.fs vr (by simp) (dropLinksBound i)
  have := node_val i; have := i.isLt
  have := field_val i 28 (by decide); have := field_val i 32 (by decide)
  have bounds : ∀ a < 2048, (block t i a).toNat ≤ 2^24 := by
    intro a ha
    have := bpVal i a ha
    change (memLoad (memStore _ _ _) (blockPtr i a) 32).toNat ≤ _
    rw [awayLoad (by omega) (by omega) (by omega)]
    exact same.bounds bd i a ha
  have effect {w : Ram} (h : Wipe t w i) (u : Ram) (eq : Agrees w u) : Unlinked (r.state k).cpu.external u := by
    refine ⟨i,?_,v.ram,w,same,h,eq⟩
    have keep : sameArea t w ((node i).toNat+24) ((node i).toNat+36) := by
      rcases h with ⟨_,rfl⟩|⟨_,freed⟩
      · exact sameArea.refl _ _ _
      exact (freed.high bounds).2.2
    unfold Removed
    rw [eq.refs i 28 (by decide),eq.refs i 32 (by decide),←same.refs i 32 (by decide)]
    unfold field
    rw [keep.load _ 32 (by omega) (by omega) (by omega),keep.load _ 32 (by omega) (by omega) (by omega)]
    unfold t
    rw [memLoad_memStore _ _ (by decide) (by decide),awayLoad (by omega) (by omega) (by omega)]
    exact ⟨rfl,rfl⟩
  have s := s.castReg 1 (num i.val) cx
  have s := s.next o i204a0d rfl trivial
  have s := s.next o i204a10 rfl rfl
  have branch := s.branch (if i.val = 0 then 0x204a9d else 0x204a16) (by
    change (if (num i.val &&& num i.val == 0) then 0x204a9d else 0x204a16) = _
    rw [indexIsZero]; simp only [decide_eq_true_eq])
  by_cases z : i.val = 0
  · exact unlinkCommit o room low s (branch.trans (ite_eq_left z)) ptr fr r12 r13 r14 r15 (effect (.inl ⟨fun h => h.1 z,rfl⟩))
  have pc := branch.trans (ite_eq_right z)
  have s := s.next o i204a16 pc trivial
  have s := s.castReg 0 (node i) (startAddr i)
  have s := s.next o i204a1d rfl (by change Readable _ (node i + 0) 8; rw [plusZero]; simpa only [show num 0 = 0 by rfl,plusZero] using s.readNode room i 0 8 (by decide))
  have s := s.next o i204a21 rfl rfl
  have branch := s.branch (if ident t i = 0 then 0x204a9d else 0x204a23) (by
    change (if condHolds 4 (cmpSpec (memLoad t (node i + 0) 64) (0#64)) then 0x204a9d else 0x204a23) = _
    rw [identIsZero]; simp only [decide_eq_true_eq])
  by_cases dead : ident t i = 0
  · exact unlinkCommit o room low s (branch.trans (ite_eq_left dead)) ptr fr r12 r13 r14 r15 (effect (.inl ⟨fun h => h.2.1 dead,rfl⟩))
  have pc := branch.trans (ite_eq_right dead)
  have s := s.next o i204a23 pc (readAt s room i 32 4 (by decide))
  have s := s.next o i204a2a rfl rfl
  have zeroLinks : field t i 28 = 0 := memLoad_memStore _ _ (by decide) (by decide) _
  have flag : condHolds 4 (cmpSpec (memLoad t (stride i + 0x222b00) 32) (0#32)) =
      decide (field t i 28 = 0 ∧ field t i 32 = 0) := by
    rw [condHolds_4,cmpSpec_ZF,show stride i + 0x222b00 = node i + num 32 from stride_field i 32 (by decide)]
    apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq,decide_eq_true_eq,zeroLinks]; exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  have branch := s.branch (if field t i 28 = 0 ∧ field t i 32 = 0 then 0x204a2c else 0x204a9d) (by
    change (if !condHolds 4 (cmpSpec (memLoad t (stride i + 0x222b00) 32) (0#32)) then 0x204a9d else 0x204a2c) = _
    rw [flag]; by_cases h : field t i 28 = 0 ∧ field t i 32 = 0
    · rw [decide_eq_true h,ite_eq_left h]; rfl
    rw [decide_eq_false h,ite_eq_right h]; rfl)
  by_cases both : field t i 28 = 0 ∧ field t i 32 = 0
  case neg =>
    exact unlinkCommit o room low s (branch.trans (ite_eq_right both)) ptr fr r12 r13 r14 r15 (effect (.inl ⟨fun h => both h.2.2,rfl⟩))
  have pc := branch.trans (ite_eq_left both)
  obtain ⟨_,w,t,exit,freed,r4,a,b,c,d⟩ := unlinkFree (i := i) o room s pc rfl rfl bounds
  have st := (freed.high bounds).1
  exact unlinkCommit o room low t exit (r4.trans ptr) (smallSaved (s.room room) fr st)
    (a.trans r12) (b.trans r13) (c.trans r14) (d.trans r15) (effect (.inr ⟨⟨z,dead,both⟩,freed⟩))

theorem unlinkAfterResolve (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x20498a)
    (ptr : v.g 4 = down sp 24) (saved : frameUnlink r k sp ret v.ram)
    (r12 : v.g 12 = reg (stage r k) 12)
    (r13 : v.g 13 = reg (stage r k) 13)
    (r14 : v.g 14 = reg (stage r k) 14)
    (r15 : v.g 15 = reg (stage r k) 15)
    (same : Agrees (r.state k).cpu.external v.ram) (bd : BlockBounds (r.state k).cpu.external)
    (bx : v.g 3 = Roles.procAddr slot) (bp : v.g 5 = down sp 8)
    (raw : RawResult v.ram sp 24 20 0x629400 (v.g 0)) :
    Mutation r k root ret sp slot false (Unlinked (r.state k).cpu.external) := by
  have s := s.next o i20498a pc trivial
  have s := s.next o i20498d rfl rfl
  have test := zeroPC (v.g 0) 0x20499e 0x20498f
  by_cases ok : v.g 0 = 0
  case neg =>
    exact unlinkReject o room low s (test.trans (ite_eq_right ok)) ptr saved r12 r13 r14 r15 _ rfl
      (raw.1.resolve_left ok)
  obtain ⟨par,tgt,_⟩ := raw.2 ok
  have s := s.castReg 5 (down sp 8) bp
  have s := s.castReg 3 (Roles.procAddr slot) bx
  let x := memLoad v.ram (down sp 20) 32
  have s := s.next o i20499e (test.trans (ite_eq_left ok)) (by change Readable _ (down sp 8 + (-num 12)) 4; rw [localDisp]; exact (s.room room).read 20 4 (by decide) (by decide))
  have s := s.castReg 1 (x.setWidth 64) (by change (memLoad v.ram (down sp 8 + (-num 12)) 32).setWidth 64 = _; rw [localDisp])
  have s := s.next o i2049a1 rfl trivial
  have s := s.next o i2049a6 rfl trivial
  have s := s.next o i2049a9 rfl rfl
  have choice := indexPC x 0x204a72 0x2049af
  by_cases miss : x = 0xffffffff
  · have a := s.next o i204a72 (choice.trans (ite_eq_left miss)) trivial
    have b := a.next o i204a79 rfl trivial
    exact unlinkReject o room low b rfl ptr saved r12 r13 r14 r15 enoent rfl (by decide)
  obtain ⟨i,eq⟩ := asSlot (tgt.resolve_left miss)
  have s := s.castReg 1 (num i.val) ((congrArg (BitVec.setWidth 64) eq).trans (ix_ext i))
  have s := s.next o i2049af (choice.trans (ite_eq_right miss)) trivial
  have s := s.castReg 2 (stride i) rfl
  have s := s.next o i2049b6 rfl trivial
  have s := s.next o i2049bb rfl (readAt s room i 16 4 (by decide))
  have s := s.next o i2049c1 rfl trivial
  have s := s.next o i2049c8 rfl trivial
  obtain ⟨s,h⟩ := s.fork o i2049ce rfl rfl 0x20498f 0x2049d0 false (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact unlinkReject o room low s pc ptr saved r12 r13 r14 r15 eisdir rfl (by decide)
  obtain ⟨parent,pa⟩ := asSlot par
  have s := s.next o i2049d0 pc (by change Readable _ (down sp 8 + (-num 16)) 4; rw [localDisp]; exact (s.room room).read 24 4 (by decide) (by decide))
  have s := s.castReg 0 (num parent.val) (by change (memLoad v.ram (down sp 8 + (-num 16)) 32).setWidth 64 = _; rw [localDisp,pa,ix_ext])
  have s := s.next o i2049d3 rfl trivial
  have s := s.castReg 0 (stride parent) rfl
  have s := s.next o i2049da rfl (readAt s room parent 20 4 (by decide))
  have s := s.next o i2049e0 rfl (readAt s room parent 16 4 (by decide))
  have s := s.next o i2049e6 rfl trivial
  have s := s.next o i2049e8 rfl trivial
  have s := s.next o i2049eb rfl (s.proc room slot 700 (by decide))
  have s := s.next o i2049f1 rfl rfl
  have s := s.next o i2049f4 rfl trivial
  have s := s.next o i2049f6 rfl trivial
  have s := s.next o i2049fd rfl trivial
  obtain ⟨s,h⟩ := s.fork o i204a01 rfl rfl 0x20498f 0x204a03 true (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact unlinkReject o room low s pc ptr saved r12 r13 r14 r15 eacces rfl (by decide)
  exact unlinkApply o room low s pc ptr saved r12 r13 r14 r15 same bd i rfl rfl

theorem sys_unlink (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x204960 sp ret) (map : Direct.Mapped r k root)
    (slot : Fin 16) (di : reg (stage r k) 7 = Roles.procAddr slot)
    (cb : ResolveABI r root) (bd : BlockBounds (r.state k).cpu.external) :
    Mutation r k root ret sp slot false (Unlinked (r.state k).cpu.external) := by
  by_cases no : Deny r k
  · exact mutDenied (sys_unlink_denied o entry.reach entry.ptr
      ⟨by rw [←down_zero sp]; exact room.cell 0 (by decide),entry.val⟩ entry.low (capabilityRead room di) no)
  obtain ⟨_,s,ptr,saved,eq,raw,r12,r13,r14,r15,bx,bp⟩ :=
    unlinkResolve o room entry map slot di no cb (cwdPart slot false)
  exact unlinkAfterResolve o room entry.low s rfl ptr saved r12 r13 r14 r15 eq bd bx bp raw

end RamfsMut
end JobChannel.HTTPS.Agent.Low
