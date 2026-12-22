import Harness.Proofs.RamfsChildren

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

def nodeZone (i : Slot) (x : Word) :=
  (node i).toNat ≤ x.toNat ∧ x.toNat < (node i).toNat+8296

theorem putFootprint {x : Word} (f : forgetMask i x) :
    0x429300 ≤ x.toNat ∨ nodeZone i x ∧
      (x.toNat < (node i).toNat+28 ∨ (node i).toNat+36 ≤ x.toNat) := by
  have := node_val i; have := i.isLt
  have a : (node i+8).toNat = (node i).toNat+8 := Pipes.small_add (a := node i) (i := 8) (by omega)
  have b : (node i+104).toNat = (node i).toNat+104 := Pipes.small_add (a := node i) (i := 104) (by omega)
  have c : (node i+16).toNat = (node i).toNat+16 := Pipes.small_add (a := node i) (i := 16) (by omega)
  have d : (node i+40).toNat = (node i).toNat+40 := Pipes.small_add (a := node i) (i := 40) (by omega)
  unfold nodeZone
  rcases f with (⟨l,h⟩|⟨l,h⟩|⟨l,h⟩)|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩
  · omega
  · omega
  · exact .inl l
  all_goals omega

theorem detachNode (m : Ram) (i : Slot) :
    memStore m (stride i + 0x222af8) (0#64) = memStore m (node i + num 24) (0#64) :=
  congrArg (fun p => memStore m p (0#64)) (stride_field i 24 (by decide))

theorem detachBound (i : Slot) : (node i + num 24).toNat+8 ≤ 0x1200000 := by
  have := i.isLt; rw [field_val _ _ (by decide)]; omega

theorem putLinks {u : Nat} {d : Nat}
    (room : Room (r.state k).cpu.external sp) (lim : d ≤ 96)
    (s : Segment r k l root P v)
    (mem : v.ram = memStore (memStore m (node i + num 24) (0#64)) (down sp d) ret)
    (cb : RamfsInodePutCb r l u root ret (down sp d) i) :
    field (r.state l).cpu.external i 28 = 0 ∧ Removed m (r.state u).cpu.external i := by
  have := node_val i; have := i.isLt
  have := field_val i 24 (by decide)
  have := field_val i 28 (by decide); have := field_val i 32 (by decide)
  have a := room.cell d lim
  have z : field (r.state l).cpu.external i 28 = 0 := by
    unfold field; rw [s.load (by omega),mem,awayLoad (by omega) a.hi (.inl (by have := a.lo; omega))]
    have split (a : Word) :
        memStore m a (0#64) = memStore (memStore m a (0#32)) (a + 4) (0#32) := by
      simp [memStore, List.range_succ, BitVec.add_assoc]
    rw [split, BitVec.add_assoc]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  have f : sameArea (r.state l).cpu.external (r.state u).cpu.external ((node i).toNat+28) ((node i).toNat+36) := by
    intro x lo hi
    apply cb.result.flow.frame _ (.inl (by omega))
    rintro (⟨b,_⟩|⟨_,h⟩)
    · omega
    have := putFootprint h; omega
  refine ⟨z,?_,?_⟩
  · unfold field; rw [f.load _ 32 (by omega) (by omega) (by omega)]; exact z
  unfold field
  rw [f.load _ 32 (by omega) (by omega) (by omega),s.load (by omega),mem,
    awayLoad (by omega) a.hi (.inl (by have := a.lo; omega)),awayLoad (by omega) (by omega) (by omega)]

theorem rmdirPut (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x2048d1)
    (ptr : v.g 4 = down sp 24) (saved : frameRmdir r k sp ret v.ram)
    (r12 : v.g 12 = reg (stage r k) 12)
    (r13 : v.g 13 = reg (stage r k) 13)
    (r14 : v.g 14 = reg (stage r k) 14)
    (r15 : v.g 15 = reg (stage r k) 15)
    (same : Agrees (r.state k).cpu.external v.ram) (put : PutABI r root)
    (i : Slot) (cx : v.g 1 = stride i) (di : v.g 7 = num i.val)
    (empty : ∀ j, ¬child (r.state k).cpu.external (ix i) j) :
    Mutation r k root ret sp slot false (RmdirPost r k root sp) := by
  have vr := s.room room
  have s := s.castReg 1 (stride i) cx
  have s := s.next o i2048d1 pc (writeAt s room i 24 8 (by decide))
  let m1 := memStore v.ram (node i + num 24) (0#64)
  have s := s.castRam m1 (detachNode v.ram i)
  unfold frameRmdir at saved
  have saved := saved.fs vr (by simp) (p := node i + num 24) (b := 0#64) (detachBound i)
  have fr := saved.localStore (s.room room) (d := 32) (b := 0x2048e1#64) (by decide) (by simp)
  have c := s.pushSlot room i2048dc o rfl 0x2048e1 0x2032e0 24 (by decide) ptr id rfl
  have call := c.caller room 0x2032e0 0x2048e1 32 (by decide) (by decide) rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _)
  obtain ⟨u,z⟩ := put _ _ _ i call c.map (c.tables room) (by
    rw [lo,c.model.regs]; change (v.g 7).setWidth 32 = _; rw [di,idx32])
  have a := c.skip room z.result (by decide) (putArea _ _)
  have keep := c.keepFrame room z.result (by decide) (putArea _ _).low fr (by simp)
  obtain ⟨before,h⟩ := putLinks (m := v.ram) room (by decide) c rfl z
  apply rmdirCommit o room low a rfl (z.result.rsp.trans (down_add sp 24 8)) keep
    ((c.pres z.result 12 (by decide)).trans r12) ((c.pres z.result 13 (by decide)).trans r13)
    ((c.pres z.result 14 (by decide)).trans r14) ((c.pres z.result 15 (by decide)).trans r15)
  intro t eq
  change Agrees (r.state u).cpu.external t at eq
  exact ⟨i,⟨(eq.refs i 28 (by decide)).trans h.1,
    (eq.refs i 32 (by decide)).trans (h.2.trans (same.refs i 32 (by decide)))⟩,empty,_,u,c.flow.order,before,z⟩

theorem rmdirApply (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x20487c)
    (ptr : v.g 4 = down sp 24) (saved : frameRmdir r k sp ret v.ram)
    (r12 : v.g 12 = reg (stage r k) 12)
    (r13 : v.g 13 = reg (stage r k) 13)
    (r14 : v.g 14 = reg (stage r k) 14)
    (r15 : v.g 15 = reg (stage r k) 15)
    (same : Agrees (r.state k).cpu.external v.ram) (put : PutABI r root)
    (i : Slot) (cx : v.g 1 = stride i) (di : v.g 7 = num i.val) :
    Mutation r k root ret sp slot false (RmdirPost r k root sp) := by
  have s := s.next o i20487c pc trivial
  have s := s.next o i20487e rfl trivial
  have s := s.next o i204883 rfl trivial
  have s := s.next o i204888 rfl trivial

  obtain ⟨_,w,s,exit,mem,result,cx',di',st,a,b,c,d⟩ :=
    childScan o room 255 1 rfl (by decide) (by decide) s rfl rfl rfl
      (setWidth_mergeGPR8 _ _) (by intro i hi h; exact h.1 (by omega))
  have fr : frameRmdir r k sp ret w.ram := mem.symm ▸ saved
  have eq : Agrees (r.state k).cpu.external w.ram := mem.symm ▸ same
  have s := s.next o i2048c1 exit trivial
  have s := s.next o i2048c8 rfl trivial
  have s := s.next o i2048cb rfl rfl
  rcases result with ⟨dl,_⟩|⟨dl,none⟩
  · apply rmdirReject o room low s _ (st.trans ptr) fr (a.trans r12) (b.trans r13)
      (c.trans r14) (d.trans r15) 0xffffffffffffffd9 rfl (by decide)
    change (if !(((w.g 2).setWidth 8 &&& 1) == 0) then 0x2047ef else 0x2048d1) = (0x2047ef : Word)
    rw [dl]; decide
  · change ∀ j, ¬child v.ram ((v.g 7).setWidth 32) j at none
    rw [di,idx32] at none
    have empty (j : Slot) : ¬child (r.state k).cpu.external (ix i) j := by
      have := node_val j; have := j.isLt
      have h := none j
      unfold child ident at h
      rw [sameArea.load same _ 64 (by omega) (by omega) (by decide),
        same.refs j 28 (by decide),same.refs j 24 (by decide)] at h
      exact h
    apply rmdirPut o room low s _ (st.trans ptr) fr (a.trans r12) (b.trans r13)
      (c.trans r14) (d.trans r15) eq put i (cx'.trans cx) (di'.trans di) empty
    change (if !(((w.g 2).setWidth 8 &&& 1) == 0) then 0x2047ef else 0x2048d1) = (0x2048d1 : Word)
    rw [dl]; decide

theorem rmdirAfterResolve (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x2047ea)
    (ptr : v.g 4 = down sp 24) (saved : frameRmdir r k sp ret v.ram)
    (r12 : v.g 12 = reg (stage r k) 12)
    (r13 : v.g 13 = reg (stage r k) 13)
    (r14 : v.g 14 = reg (stage r k) 14)
    (r15 : v.g 15 = reg (stage r k) 15)
    (same : Agrees (r.state k).cpu.external v.ram) (put : PutABI r root)
    (bx : v.g 3 = Roles.procAddr slot) (bp : v.g 5 = down sp 8)
    (raw : RawResult v.ram sp 24 20 0x629400 (v.g 0)) :
    Mutation r k root ret sp slot false (RmdirPost r k root sp) := by
  have s := s.next o i2047ea pc trivial
  have s := s.next o i2047ed rfl rfl
  have test := zeroPC (v.g 0) 0x2047fe 0x2047ef
  by_cases ok : v.g 0 = 0
  case neg =>
    exact rmdirReject o room low s (test.trans (ite_eq_right ok)) ptr saved r12 r13 r14 r15 _ rfl
      (raw.1.resolve_left ok)
  obtain ⟨par,tgt,_⟩ := raw.2 ok
  have s := s.castReg 5 (down sp 8) bp
  have s := s.castReg 3 (Roles.procAddr slot) bx
  let x := memLoad v.ram (down sp 20) 32
  have s := s.next o i2047fe (test.trans (ite_eq_left ok)) (by change Readable _ (down sp 8 + (-num 12)) 4; rw [localDisp]; exact (s.room room).read 20 4 (by decide) (by decide))
  have s := s.castReg 7 (x.setWidth 64) (by change (memLoad v.ram (down sp 8 + (-num 12)) 32).setWidth 64 = _; rw [localDisp])
  have s := s.next o i204801 rfl trivial
  have s := s.next o i204806 rfl trivial
  have s := s.next o i204809 rfl rfl
  have choice := indexPC x 0x2048e8 0x20480f
  by_cases miss : x = 0xffffffff
  · have a := s.next o i2048e8 (choice.trans (ite_eq_left miss)) trivial
    have b := a.next o i2048ef rfl trivial
    exact rmdirReject o room low b rfl ptr saved r12 r13 r14 r15 enoent rfl (by decide)
  obtain ⟨i,eq⟩ := asSlot (tgt.resolve_left miss)
  have s := s.castReg 7 (num i.val) ((congrArg (BitVec.setWidth 64) eq).trans (ix_ext i))
  have s := s.next o i20480f (choice.trans (ite_eq_right miss)) trivial
  have s := s.castReg 1 (stride i) rfl
  have s := s.next o i204816 rfl trivial
  have s := s.next o i20481b rfl (readAt s room i 16 4 (by decide))
  have s := s.next o i204821 rfl trivial
  have s := s.next o i204828 rfl trivial
  obtain ⟨s,h⟩ := s.fork o i20482e rfl rfl 0x2047ef 0x204830 true (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact rmdirReject o room low s pc ptr saved r12 r13 r14 r15 enotdir rfl (by decide)
  have s := s.next o i204830 pc trivial
  have s := s.next o i204837 rfl trivial
  obtain ⟨s,h⟩ := s.fork o i20483a rfl rfl 0x2047ef 0x20483c false (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact rmdirReject o room low s pc ptr saved r12 r13 r14 r15 einval rfl (by decide)
  have s := s.next o i20483c pc (s.readLow room 0x629400 1 (by decide) (by decide))
  obtain ⟨s,h⟩ := s.fork o i204843 rfl rfl 0x2047ef 0x204845 false (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact rmdirReject o room low s pc ptr saved r12 r13 r14 r15 einval rfl (by decide)
  obtain ⟨parent,pa⟩ := asSlot par
  have s := s.next o i204845 pc (by change Readable _ (down sp 8 + (-num 16)) 4; rw [localDisp]; exact (s.room room).read 24 4 (by decide) (by decide))
  have s := s.castReg 0 (num parent.val) (by change (memLoad v.ram (down sp 8 + (-num 16)) 32).setWidth 64 = _; rw [localDisp,pa,ix_ext])
  have s := s.next o i204848 rfl trivial
  have s := s.castReg 0 (stride parent) rfl
  have s := s.next o i20484f rfl (readAt s room parent 20 4 (by decide))
  have s := s.next o i204855 rfl (readAt s room parent 16 4 (by decide))
  have s := s.next o i20485b rfl trivial
  have s := s.next o i20485d rfl trivial
  have s := s.next o i204860 rfl (s.proc room slot 700 (by decide))
  have s := s.next o i204866 rfl rfl
  have s := s.next o i204869 rfl trivial
  have s := s.next o i20486b rfl trivial
  have s := s.next o i204872 rfl trivial
  obtain ⟨s,h⟩ := s.fork o i204876 rfl rfl 0x2047ef 0x20487c true (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact rmdirReject o room low s pc ptr saved r12 r13 r14 r15 eacces rfl (by decide)
  exact rmdirApply o room low s pc ptr saved r12 r13 r14 r15 same put i rfl rfl

theorem sys_rmdir (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x2047c0 sp ret) (map : Direct.Mapped r k root)
    (slot : Fin 16) (di : reg (stage r k) 7 = Roles.procAddr slot)
    (cb : ResolveABI r root) (put : PutABI r root) :
    Mutation r k root ret sp slot false (RmdirPost r k root sp) := by
  by_cases no : Deny r k
  · exact mutDenied (sys_rmdir_denied o entry.reach entry.ptr
      ⟨by rw [←down_zero sp]; exact room.cell 0 (by decide),entry.val⟩ entry.low (capabilityRead room di) no)
  obtain ⟨_,s,ptr,saved,eq,raw,r12,r13,r14,r15,bx,bp⟩ :=
    rmdirResolve o room entry map slot di no cb (cwdPart slot false)
  exact rmdirAfterResolve o room entry.low s rfl ptr saved r12 r13 r14 r15 eq put bx bp raw

end RamfsMut
end JobChannel.HTTPS.Agent.Low
