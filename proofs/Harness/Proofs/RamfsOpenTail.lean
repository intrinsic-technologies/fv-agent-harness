import Harness.Proofs.RamfsOpenFrame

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

variable {slot : Fin 16} {m m' : Ram} {fd : Fin 32} {i : Fin 128} {ino : Slot}

def FsLower (m m' : Ram) := sameArea m m' 0x20d000 0x222ae0

theorem FsLower.ends (same : FsLower m m') (ends : LiveEnds m) : LiveEnds m' := by
  intro i hi
  rw [same.ofile (by decide) (by decide) (by decide)]
  exact ends i hi

theorem Segment.liveEnds (s : Segment r k l root P v) (ends : LiveEnds v.ram) :
    LiveEnds (r.state l).cpu.external := by
  intro i hi
  have := ofileAddr_bounds i
  unfold ofileRefs; rw [s.load (by omega)]; exact ends i hi

theorem liveStack {b : Word} (room : Room (r.state k).cpu.external sp) (ends : LiveEnds m)
    (d : Nat) (bd : d ≤ 96) (sm : 8 ≤ d) : LiveEnds (memStore m (down sp d) b) :=
  FsLower.ends (restrictArea (stackSame (b := b) room d bd sm) _ _ (by decide) (by decide)) ends

theorem openOfile (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (s : Opening r k l root sp slot v) (entry : Caller r l root 0x202160 (down sp 80) 0x203e75)
    (kind : fileKind ((v.g 7).setWidth 32)) (idx : (v.g 6).setWidth 32 = ix ino)
    (fl : (v.g 2).setWidth 32 = lo (stage r k) 2 &&& 0x403)
    (ends : LiveEnds v.ram) (saved : frameOpen r k sp ret v.ram)
    (numfd : memLoad v.ram (down sp 64) 64 = num fd.val) :
    ∃ u, Opening r k u root sp slot (Code.initial r u 0x203e75) ∧
      reg (stage r u) 4 = down sp 72 ∧ regKept v.g (reg (stage r u)) ∧
      frameOpen r k sp ret (r.state u).cpu.external ∧
      memLoad (r.state u).cpu.external (down sp 64) 64 = num fd.val ∧
      (reg (stage r u) 0 = emfile ∨ ∃ i : Fin 128, reg (stage r u) 0 = num i.val ∧ Obtained r k root i) := by
  have ent : Entering r l root 0x202160 0x203e75 1 := by
    refine ⟨entry.reach,Stack.start ?_ ?_,entry.low⟩
    · rw [entry.ptr]; constructor
      · rw [show down sp 80 - 8 = down sp 88 from down_sub sp 80 8]
        exact s.flow.cell (room.cell _ (by decide))
      · trivial
    · rw [entry.ptr]
      exact ⟨s.flow.cell (room.cell _ (by decide)),entry.val⟩
  have bound : (lo (stage r l) 6).toNat < 256 := by
    rw [lo,s.model.regs,idx,ix_val]; exact ino.isLt
  have hk : fileKind (lo (stage r l) 7) := by rw [lo,s.model.regs]; exact kind
  have hf : lo (stage r l) 2 = lo (stage r k) 2 &&& 0x403 := by rw [lo,s.model.regs]; exact fl
  obtain ⟨u,z⟩ := ofile_alloc o ent s.map (s.tables room) (fun _ => bound)
  have res := z.abi
  rw [entry.ptr] at res
  have live := s.liveEnds ends
  have low : ∀ x, allocEdit (r.state l).cpu.external (lo (stage r l) 6) x → x.toNat < 0x1200000 :=
    fun _ h => allocEdit_bound h
  unfold frameOpen at saved
  refine ⟨u,s.afterCall room res (by decide) ?_ (fun x h => Nat.lt_trans (low x h) (by decide)),
    res.rsp.trans (down_add sp 72 8),s.pres res,s.keepFrame room res (by decide) low saved (by simp),
    (s.localEq room res (by decide) low 64 64 (by decide) (by decide)).trans numfd,?_⟩
  · rintro x (⟨i,f,b⟩|⟨a,b,_⟩)
    · exact .inr (.inr (.inl ⟨i,f.nonBoot live,b⟩))
    · exact .inr (.inl ⟨a,by omega⟩)
  · rcases z.outcome with ⟨bad,_⟩|⟨i,f,ax,_⟩
    · exact .inl bad
    · exact .inr ⟨i,ax,f.nonBoot live,l,u,s.flow.order,z,f,ax,hf,hk,bound⟩

theorem pushLocal (room : Room (r.state k).cpu.external sp) (x : Word) :
    memLoad (memStore m (down sp 80) x) (down sp 64) 64 = memLoad m (down sp 64) 64 :=
  stackAway room (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pushOpen (room : Room m sp) (h : frameOpen r k sp ret m) (x : Word) :
    frameOpen r k sp ret (memStore m (down sp 80) x) := by
  unfold frameOpen at *
  exact h.localStore room (by decide) (by simp)

theorem readAt (s : Segment r k l root P v) (room : Room (r.state k).cpu.external sp)
    (i : Slot) (off n : Nat) (bd : off+n ≤ 8296) :
    Readable v (stride i + num (0x222ae0+off)) n := by
  rw [stride_field _ _ (by omega)]
  exact s.readNode room i off n bd

theorem writeAt (s : Path r k l root sp P v) (room : Room (r.state k).cpu.external sp)
    (i : Slot) (off n : Nat) (bd : off+n ≤ 8296) :
    WritableBytes v (stride i + num (0x222ae0+off)) n (locked (arena sp P)) := by
  rw [stride_field _ _ (by omega)]
  exact s.writeNode room i off n bd

theorem dropLinks (m : Ram) (i : Slot) :
    memStore m (stride i + 0x222afc) (0#32) = memStore m (node i + num 28) (0#32) :=
  congrArg (fun p => memStore m p (0#32)) (stride_field i 28 (by decide))

theorem dropLinksBound (i : Slot) : (node i + num 28).toNat+4 ≤ 0x1200000 := by
  have := i.isLt; rw [field_val _ _ (by decide)]; omega

theorem rollback (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (cb : PutABI r root)
    (s : Opening r k l root sp slot v) (pc : v.pc = 0x203ed3)
    (ptr : v.g 4 = down sp 72) (saved : frameOpen r k sp ret v.ram)
    (ax : v.g 0 = emfile) (r12 : v.g 12 = stride ino) (r15 : v.g 15 = num ino.val) :
    OpenDone r k root ret sp slot ∧
    ∃ a b, k ≤ a ∧ field (r.state a).cpu.external ino 28 = 0 ∧
      RamfsInodePutCb r a b root 0x203eea (down sp 80) ino := by
  have vroom := s.room room
  have s := s.castReg 12 (stride ino) r12
  have s := s.next o i203ed3 pc (writeAt s room ino 28 4 (by decide))
  let m1 := memStore v.ram (node ino + num 28) (0#32)
  have s := s.castRam m1 (dropLinks v.ram ino)
  have s := s.next o i203edf rfl trivial
  have s := s.next o i203ee2 rfl trivial
  unfold frameOpen at saved
  have saved := saved.fs vroom (by simp)
    (p := node ino + num 28) (b := 0#32) (dropLinksBound ino)
  have fr := pushOpen (s.room room) saved 0x203eea
  have c := s.pushSlot room i203ee5 o rfl 0x203eea 0x2032e0 72 (by decide) ptr id rfl
  have entry := c.caller room 0x2032e0 0x203eea 80 (by decide) (by decide) rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _)
  obtain ⟨u,z⟩ := cb _ _ _ ino entry c.map (c.tables room) (by
    rw [lo,c.model.regs]
    change (((v.g 15).setWidth 32).setWidth 64).setWidth 32 = _
    rw [r15,lo_of_setWidth64,idx32])
  have a := c.skip room z.result (by decide) (putArea _ _)
  unfold frameOpen at fr
  have keep := c.keepFrame room z.result (by decide) (putArea _ _).low fr (by simp)
  have b := a.next o i203eea rfl trivial
  have d := b.next o i203eed rfl trivial
  refine ⟨openReject o room low d rfl (z.result.rsp.trans (down_add sp 72 8)) keep emfile
    ((c.pres z.result 3 (by decide)).trans ax) (by decide),_,u,c.flow.order,?_,z⟩
  have := dropLinksBound ino; have := room.cell 80 (by decide)
  unfold field; rw [c.load (by omega)]
  change memLoad (memStore m1 (down sp 80) (0x203eea#64)) _ _ = _
  rw [awayLoad (by omega) this.hi (.inl (by have := this.lo; omega))]; unfold m1; rw [memLoad_memStore _ _ (by decide) (by decide)]; rfl

theorem openTruncate (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (cb : TruncateABI r root)
    (s : Opening r k l root sp slot v) (pc : v.pc = 0x203e9e) (ptr : v.g 4 = down sp 72)
    (saved : frameOpen r k sp ret v.ram) (bp : v.g 5 = down sp 8)
    (bx : v.g 3 = reg (stage r k) 2) (proc : v.g 14 = Roles.procAddr slot)
    (first : FirstFd (r.state k).cpu.external slot fd)
    (numfd : memLoad v.ram (down sp 64) 64 = num fd.val)
    (got : Obtained r k root i) (ax : v.g 0 = num i.val) (r15 : v.g 15 = num ino.val) :
    OpenDone r k root ret sp slot ∧ ∃ a b, k ≤ a ∧ RamfsTruncateCb r a b root 0x203ea9 (down sp 80) ino := by
  have a := s.next o i203e9e pc trivial
  have b := a.next o i203ea1 rfl trivial
  have c := b.pushSlot room i203ea4 o rfl 0x203ea9 0x203270 72 (by decide) ptr id rfl
  have entry := c.caller room 0x203270 0x203ea9 80 (by decide) (by decide) rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _)
  obtain ⟨u,z⟩ := cb _ _ _ ino entry c.map (c.tables room) (by
    rw [lo,c.model.regs]
    change (((v.g 15).setWidth 32).setWidth 64).setWidth 32 = _
    rw [r15,lo_of_setWidth64,idx32])
  have a := c.skip room z.result (by decide) (truncArea _)
  have fr := pushOpen (s.room room) saved 0x203ea9
  unfold frameOpen at fr
  have keep := c.keepFrame room z.result (by decide) (truncArea _).low fr (by simp)
  have b := a.next o i203ea9 rfl trivial
  exact ⟨openInstall o room low b rfl (z.result.rsp.trans (down_add sp 72 8)) keep
    ((c.pres z.result 5 (by decide)).trans bp) ((c.pres z.result 3 (by decide)).trans bx)
    ((c.pres z.result 14 (by decide)).trans proc) first
    ((c.localEq room z.result (by decide) (truncArea _).low 64 64 (by decide) (by decide)).trans
      ((pushLocal room 0x203ea9).trans numfd)) got ((c.pres z.result 15 (by decide)).trans ax),
    _,u,c.flow.order,z⟩

structure OpenABI (r : KernelRun) (root : Word) : Prop where
  resolve : ResolveABI r root
  alloc : AllocABI r root
  put : PutABI r root
  truncate : TruncateABI r root

theorem afterOfile (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (cb : OpenABI r root)
    (s : Opening r k l root sp slot v) (pc : v.pc = 0x203e75) (ptr : v.g 4 = down sp 72)
    (saved : frameOpen r k sp ret v.ram) (bp : v.g 5 = down sp 8)
    (bx : v.g 3 = reg (stage r k) 2) (proc : v.g 14 = Roles.procAddr slot)
    (first : FirstFd (r.state k).cpu.external slot fd)
    (numfd : memLoad v.ram (down sp 64) 64 = num fd.val)
    (r12 : v.g 12 = stride ino) (r15 : v.g 15 = num ino.val)
    (out : v.g 0 = emfile ∨ ∃ i : Fin 128, v.g 0 = num i.val ∧ Obtained r k root i) :
    OpenDone r k root ret sp slot := by
  have a := s.next o i203e75 pc trivial
  have b := a.next o i203e78 rfl rfl
  have test := signPC (v.g 0) 0x203ece 0x203e7a
  rcases out with bad|⟨i,ax,got⟩
  · have c := b.next o i203ece (test.trans (by rw [bad]; decide)) trivial
    have d := c.next o i203ed1 rfl rfl
    rcases splitPC d (((v.g 13).setWidth 32 &&& (v.g 13).setWidth 32) == 0)
        0x203efe 0x203ed3 rfl with ⟨p,_⟩|⟨p,_⟩
    · exact openReject o room low d p ptr saved emfile bad (by decide)
    · exact (rollback o room low cb.put d p ptr saved bad r12 r15).1
  have c := b.next o i203e7a (test.trans (by
    rw [ax,notSign _ (by have := i.isLt; omega)]; rfl)) trivial
  have d := c.next o i203e80 rfl rfl
  rcases splitPC d (((v.g 3).setWidth 32 &&& (0x200#32)) == 0) 0x203eac 0x203e82 rfl with ⟨p,_⟩|⟨p,_⟩
  · exact openInstall o room low d p ptr saved bp bx proc first numfd got ax
  have e := d.next o i203e82 p trivial
  have f := e.next o i203e85 rfl rfl
  rcases splitPC f (!(((v.g 13).setWidth 32 &&& (v.g 13).setWidth 32) == 0))
      0x203eac 0x203e87 rfl with ⟨p,_⟩|⟨p,_⟩
  · exact openInstall o room low f p ptr saved bp bx proc first numfd got ax
  have g := f.next o i203e87 p trivial
  have h := g.next o i203e8f rfl trivial
  have j := h.next o i203e94 rfl (by
    change Readable _ ((v.g 12 + 0x222af0) + 0) 4
    rw [r12,show stride ino + 0x222af0 + 0 = stride ino + 0x222af0 from BitVec.add_zero _]
    exact readAt h room ino 16 4 (by decide))
  have k' := j.next o i203e96 rfl trivial
  have n := k'.next o i203e9c rfl rfl
  let mode := memLoad v.ram ((v.g 12 + 0x222af0) + 0) 32
  rcases splitPC n (condHolds 4 (cmpSpec ((((0xf000#32) &&& mode).setWidth 64).setWidth 32) (0x4000#32)))
      0x203eac 0x203e9e rfl with ⟨p,_⟩|⟨p,_⟩
  · exact openInstall o room low n p ptr saved bp bx proc first numfd got ax
  · exact (openTruncate o room low cb.truncate n p ptr saved bp bx proc first numfd got ax r15).1

theorem kindClass (bit : Bool) (x : Word) :
    fileKind (((((mergeGPR 8 (if bit then 1#8 else 0#8) ((x.setWidth 32 ^^^ x.setWidth 32).setWidth 64)).setWidth 32)
      + 1).setWidth 64).setWidth 32) := by
  rw [xorLow,lo_of_setWidth64]; cases bit <;> unfold fileKind <;> decide

theorem openCommon (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (cb : OpenABI r root)
    (s : Opening r k l root sp slot v) (pc : v.pc = 0x203e3c) (ptr : v.g 4 = down sp 72)
    (saved : frameOpen r k sp ret v.ram) (bp : v.g 5 = down sp 8)
    (bx : v.g 3 = reg (stage r k) 2) (proc : v.g 14 = Roles.procAddr slot)
    (first : FirstFd (r.state k).cpu.external slot fd)
    (dx : v.g 2 = num fd.val) (ends : LiveEnds v.ram)
    (target : memLoad v.ram (down sp 52) 32 = ix ino) :
    OpenDone r k root ret sp slot := by
  have a := s.next o i203e3c pc (by
    change WritableBytes _ (v.g 5 + (-num 56)) 8 _
    rw [bp,localDisp]; exact (s.room room).write 64 8 (by decide) (by decide))
  let mm := memStore v.ram (down sp 64) (num fd.val)
  have a := a.castRam mm (by
    change memStore v.ram (v.g 5 + (-num 56)) (v.g 2) = _
    rw [bp,localDisp,dx])
  have b := a.next o i203e40 rfl (by
    change Readable _ (v.g 5 + (-num 44)) 4
    rw [bp,localDisp]; exact (a.room room).read 52 4 (by decide) (by decide))
  have b := b.castReg 15 (num ino.val) (by
    change (memLoad mm (v.g 5 + (-num 44)) 32).setWidth 64 = _
    rw [bp,localDisp]; unfold mm
    rw [stackAway room (by decide) (by decide) (by decide) (by decide) (by decide),target,ix_ext])
  have c := b.next o i203e44 rfl trivial
  have c := c.castReg 12 (stride ino) rfl
  have d := c.next o i203e4b rfl trivial
  have e := d.next o i203e50 rfl (readAt d room ino 16 4 (by decide))
  have f := e.next o i203e58 rfl trivial
  have g := f.next o i203e5a rfl trivial
  have h := g.next o i203e5f rfl rfl
  have n := h.next o i203e63 rfl trivial
  have j := n.next o i203e65 rfl trivial
  have t := j.next o i203e67 rfl trivial
  have y := t.next o i203e6d rfl trivial
  have w := y.pushSlot room i203e70 o rfl 0x203e75 0x202160 72 (by decide) ptr id rfl
  have entry := w.caller room 0x202160 0x203e75 80 (by decide) (by decide) rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _)
  have ends' : LiveEnds mm := liveStack room ends 64 (by decide) (by decide)
  have fr : frameOpen r k sp ret mm := by
    unfold frameOpen at *
    exact saved.localStore (s.room room) (by decide) (by simp)
  let mode := memLoad mm (stride ino + 0x222af0) 32
  let bit := condHolds 4 (cmpSpec ((((0xf000#32) &&& mode).setWidth 64).setWidth 32) (0x4000#32))
  obtain ⟨u,z,st,keep,sv,numfd,out⟩ := openOfile (ino := ino) (fd := fd) o room w entry
    (kindClass bit (v.g 7)) (by
      change ((((num ino.val).setWidth 32).setWidth 64).setWidth 32) = _
      rw [lo_of_setWidth64,idx32]) (by
      change (((((v.g 3).setWidth 32).setWidth 64).setWidth 32 &&& (0x403#32)).setWidth 64).setWidth 32 = _
      rw [bx,lo_of_setWidth64,lo_of_setWidth64]; rfl)
    (liveStack (b := 0x203e75) room ends' 80 (by decide) (by decide))
    (pushOpen (a.room room) fr 0x203e75)
    ((pushLocal room 0x203e75).trans (memLoad_memStore _ _ (by decide) (by decide) _))
  exact afterOfile (ino := ino) o room low cb z rfl st sv ((keep 5 (by decide)).trans bp)
    ((keep 3 (by decide)).trans bx) ((keep 14 (by decide)).trans proc) first numfd
    (keep 12 (by decide)) (keep 15 (by decide)) out

theorem Segment.fork (s : Segment r k l root P v) (o : Ordinary r) (i : Site)
    (pc : v.pc = i.pc) (g : i.guard v (locked P)) (t f : Word) (inv : Bool)
    (shape : ∀ w, (i.step w).pc = if (if inv then !w.bit else w.bit) then t else f) :
    Segment r k (l+1) root P (i.step v) ∧
      (((i.step v).pc = t ∧ (if inv then !v.bit else v.bit) = true) ∨
       ((i.step v).pc = f ∧ (if inv then !v.bit else v.bit) = false)) := by
  have d := s.next o i pc g
  exact ⟨d,splitPC d _ _ _ (shape v)⟩

end RamfsMut
end JobChannel.HTTPS.Agent.Low
