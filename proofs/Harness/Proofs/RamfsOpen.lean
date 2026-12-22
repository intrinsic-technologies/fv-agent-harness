import Harness.Proofs.RamfsOpenTail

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

variable {slot : Fin 16} {fd : Fin 32} {ino : Slot}

def enoent : Word := 0xfffffffffffffffe
def eisdir : Word := 0xffffffffffffffeb
def einval : Word := 0xffffffffffffffea
def eexist : Word := 0xffffffffffffffef

theorem openPermission (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (cb : OpenABI r root)
    (s : Opening r k l root sp slot v) (pc : v.pc = 0x203e06) (ptr : v.g 4 = down sp 72)
    (saved : frameOpen r k sp ret v.ram) (bp : v.g 5 = down sp 8)
    (bx : v.g 3 = reg (stage r k) 2) (proc : v.g 14 = Roles.procAddr slot)
    (first : FirstFd (r.state k).cpu.external slot fd)
    (dx : v.g 2 = num fd.val) (ends : LiveEnds v.ram)
    (target : memLoad v.ram (down sp 52) 32 = ix ino) (cx : v.g 1 = stride ino) : OpenDone r k root ret sp slot := by
  have s := s.castReg 1 (stride ino) cx
  have s := s.castReg 14 (Roles.procAddr slot) proc
  have s := s.next o i203e06 pc (readAt s room ino 20 4 (by decide))
  have s := s.next o i203e0c rfl (readAt s room ino 16 4 (by decide))
  have s := s.next o i203e12 rfl trivial
  have s := s.next o i203e14 rfl trivial
  have s := s.next o i203e17 rfl (s.proc room slot 700 (by decide))
  have s := s.next o i203e1e rfl rfl
  have s := s.next o i203e21 rfl trivial
  have s := s.next o i203e23 rfl trivial
  have s := s.next o i203e25 rfl rfl
  have s := s.next o i203e29 rfl trivial
  have s := s.next o i203e30 rfl trivial
  have s := s.next o i203e33 rfl trivial
  obtain ⟨s,h⟩ := s.fork o i203e36 rfl rfl 0x203efe 0x203e3c false (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact openReject o room low s pc ptr saved eacces rfl (by decide)
  · exact openCommon o room low cb s pc ptr saved bp bx rfl first dx ends target

private theorem dirError (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (s : Opening r k l root sp slot v) (pc : v.pc = 0x203e30)
    (ptr : v.g 4 = down sp 72) (saved : frameOpen r k sp ret v.ram) (ax : v.g 0 = eisdir)
    (si : v.g 6 = 0) : OpenDone r k root ret sp slot := by
  have a := s.next o i203e30 pc trivial
  have b := a.next o i203e33 rfl trivial
  have c := b.next o i203e36 rfl rfl
  apply openReject o room low c _ ptr saved eisdir ax (by decide)
  change (if ((v.g 6).setWidth 8 &&& (v.g 6).setWidth 8 == 0) then 0x203efe else 0x203e3c) = (0x203efe : Word)
  rw [si]; decide

theorem openExisting (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (cb : OpenABI r root)
    (s : Opening r k l root sp slot v) (pc : v.pc = 0x203cf3) (ptr : v.g 4 = down sp 72)
    (saved : frameOpen r k sp ret v.ram) (bp : v.g 5 = down sp 8)
    (bx : v.g 3 = reg (stage r k) 2) (proc : v.g 14 = Roles.procAddr slot)
    (first : FirstFd (r.state k).cpu.external slot fd)
    (dx : v.g 2 = num fd.val) (ends : LiveEnds v.ram)
    (target : memLoad v.ram (down sp 52) 32 = ix ino) (cx : v.g 1 = num ino.val) : OpenDone r k root ret sp slot := by
  have s := s.castReg 1 (num ino.val) cx
  have s := s.next o i203cf3 pc trivial
  have s := s.next o i203cf5 rfl trivial
  have s := s.next o i203cf7 rfl trivial
  have s := s.next o i203cfe rfl trivial
  obtain ⟨s,h⟩ := s.fork o i203d02 rfl rfl 0x203efe 0x203d08 false (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact openReject o room low s pc ptr saved eexist rfl (by decide)
  have s := s.next o i203d08 pc trivial
  have s := s.castReg 1 (stride ino) rfl
  have s := s.next o i203d0f rfl trivial
  have s := s.next o i203d14 rfl (readAt s room ino 16 4 (by decide))
  have s := s.next o i203d1a rfl trivial
  obtain ⟨s,h⟩ := s.fork o i203d1f rfl rfl 0x203de1 0x203d25 true (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · have s := s.next o i203de1 pc trivial
    have s := s.next o i203de3 rfl trivial
    have s := s.next o i203de7 rfl rfl
    have s := s.next o i203dea rfl trivial
    have s := s.next o i203ded rfl trivial
    have s := s.next o i203df4 rfl trivial
    have s := s.next o i203df9 rfl rfl
    have s := s.next o i203dfc rfl trivial
    have s := s.next o i203dfe rfl trivial
    have s := s.next o i203e01 rfl trivial
    have s := s.next o i203e04 rfl trivial
    exact openPermission o room low cb s rfl ptr saved bp bx proc first dx ends target rfl
  have s := s.next o i203d25 pc trivial
  have s := s.castReg 6 0 (xorLow ((~~~(((v.g 3).setWidth 32).setWidth 64).setWidth 32).setWidth 64))
  have s := s.next o i203d27 rfl trivial
  have s := s.next o i203d2e rfl trivial
  obtain ⟨s,h⟩ := s.fork o i203d34 rfl rfl 0x203e30 0x203d3a true (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact dirError o room low s pc ptr saved rfl rfl
  have s := s.next o i203d3a pc trivial
  have s := s.next o i203d3f rfl trivial
  obtain ⟨s,h⟩ := s.fork o i203d42 rfl rfl 0x203e06 0x203d48 false (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact openPermission o room low cb s pc ptr saved bp bx proc first dx ends target rfl
  · have s := s.next o i203d48 pc trivial
    exact dirError o room low s rfl ptr saved rfl rfl

theorem openCreate (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (cb : OpenABI r root)
    (s : Opening r k l root sp slot v) (pc : v.pc = 0x203d55) (ptr : v.g 4 = down sp 72)
    (saved : frameOpen r k sp ret v.ram) (bp : v.g 5 = down sp 8)
    (bx : v.g 3 = reg (stage r k) 2) (proc : v.g 14 = Roles.procAddr slot)
    (first : FirstFd (r.state k).cpu.external slot fd)
    (dx : v.g 2 = num fd.val) (ends : LiveEnds v.ram)
    (par : Slot) (parent : memLoad v.ram (down sp 56) 32 = ix par) : OpenDone r k root ret sp slot := by
  have s := s.castReg 5 (down sp 8) bp
  have s := s.castReg 14 (Roles.procAddr slot) proc
  have s := s.next o i203d55 pc trivial
  have s := s.next o i203d5c rfl trivial
  obtain ⟨s,h⟩ := s.fork o i203d5f rfl rfl 0x203efe 0x203d65 false (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact openReject o room low s pc ptr saved enoent rfl (by decide)
  have s := s.next o i203d65 pc (by change Readable _ (down sp 8 + (-num 48)) 4; rw [localDisp]; exact (s.room room).read 56 4 (by decide) (by decide))
  have s := s.castReg 7 (num par.val) (by change (memLoad v.ram (down sp 8 + (-num 48)) 32).setWidth 64 = _; rw [localDisp,parent,ix_ext])
  have s := s.next o i203d68 rfl trivial
  have s := s.castReg 6 (stride par) rfl
  have s := s.next o i203d6f rfl (readAt s room par 28 4 (by decide))
  obtain ⟨s,h⟩ := s.fork o i203d76 rfl rfl 0x203efe 0x203d7c false (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact openReject o room low s pc ptr saved enoent rfl (by decide)
  have s := s.next o i203d7c pc (s.proc room slot 700 (by decide))
  have s := s.next o i203d83 rfl (readAt s room par 16 4 (by decide))
  have s := s.next o i203d89 rfl trivial
  have s := s.next o i203d8c rfl trivial
  have s := s.next o i203d90 rfl (readAt s room par 20 4 (by decide))
  have s := s.next o i203d96 rfl rfl
  have s := s.next o i203d9a rfl trivial
  have s := s.next o i203d9d rfl trivial
  have s := s.next o i203da4 rfl trivial
  obtain ⟨s,h⟩ := s.fork o i203da8 rfl rfl 0x203efe 0x203dae true (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact openReject o room low s pc ptr saved eacces rfl (by decide)
  have s := s.next o i203dae pc trivial
  have s := s.next o i203db1 rfl trivial
  have s := s.next o i203db4 rfl trivial
  have s := s.next o i203dba rfl trivial
  have s := s.next o i203dc0 rfl trivial

  have c := s.pushSlot room i203dc5 o rfl 0x203dca 0x203b60 72 (by decide) ptr id rfl
  have entry := c.caller room 0x203b60 0x203dca 80 (by decide) (by decide) rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _)
  obtain ⟨u,out,z⟩ := cb.alloc _ _ _ entry c.map (c.tables room) (by
    rw [lo,c.model.regs]; change ((num par.val).setWidth 32).toNat < _
    rw [idx32,ix_val]; exact par.isLt) (c.model.regs 6)
  have fr := pushOpen (s.room room) saved 0x203dca
  unfold frameOpen at fr
  have sv := c.keepFrame room z.result (by decide) (allocArea _).low fr (by simp)
  have st := z.result.rsp.trans (down_add sp 72 8)
  have a := c.skip room z.result (by decide) (allocArea _)
  have b := a.next o i203dca rfl trivial
  have g := b.next o i203dcd rfl rfl
  have test := signPC (reg (stage r u) 0) 0x203eef 0x203dd3
  have regax := z.value
  cases result : out with
  | none =>
    rw [result] at regax
    change reg (stage r u) 0 = 0xffffffffffffffe4 at regax
    have t := g.next o i203eef (test.trans (by rw [regax]; decide)) trivial
    have y := t.next o i203ef2 rfl trivial
    have w := y.next o i203ef5 rfl trivial
    have q := w.next o i203ef8 rfl rfl
    refine openReject o room low q ?_ st sv 0xffffffffffffffe4 regax (by decide)
    change (if !((reg (stage r u) 0 &&& reg (stage r u) 0).msb) then 0x203e3c else 0x203efe) = (0x203efe : Word)
    rw [regax]; decide
  | some ino =>
    rw [result] at regax
    change reg (stage r u) 0 = num ino.val at regax
    have pos := notSign ino.val ino.isLt
    have rbp : reg (stage r u) 5 = down sp 8 := c.pres z.result 5 (by decide)
    have g := g.castReg 5 (down sp 8) rbp
    have t := g.next o i203dd3 (test.trans (by rw [regax,pos]; rfl)) (by
      change WritableBytes _ (down sp 8 + (-num 44)) 4 _
      rw [localDisp]; exact (g.room room).write 52 4 (by decide) (by decide))
    let mm := memStore (r.state u).cpu.external (down sp 52) (ix ino)
    have t := t.castRam mm (by
      change memStore (r.state u).cpu.external (down sp 8 + (-num 44)) ((reg (stage r u) 0).setWidth 32) = _
      rw [localDisp,regax,idx32])
    have frame : frameOpen r k sp ret mm := sv.localStore (a.room room) (by decide) (by simp)
    have same : FsLower (memStore v.ram (down sp 80) (0x203dca#64)) (r.state u).cpu.external := by
      apply c.sameArea z.result.flow (by decide)
      rintro x l h (⟨b,_⟩|b)
      · omega
      · have := (allocArea _ _ b).1; omega
    have old := same.ends (liveStack (b := 0x203dca) room ends 80 (by decide) (by decide))
    have live : LiveEnds mm := FsLower.ends
      (restrictArea (stackSame (b := ix ino) room 52 (by decide) (by decide)) _ _ (by decide) (by decide)) old
    have s := t.next o i203dd6 rfl trivial
    have s := s.next o i203ddc rfl trivial
    have s := s.next o i203ef2 rfl trivial
    have s := s.next o i203ef5 rfl trivial
    have s := s.next o i203ef8 rfl rfl
    refine openCommon (ino := ino) o room low cb s ?_ st frame rfl
      ((c.pres z.result 3 (by decide)).trans bx) (c.pres z.result 14 (by decide)) first
      ((c.pres z.result 12 (by decide)).trans dx) live (memLoad_memStore _ _ (by decide) (by decide) _)
    change (if !((reg (stage r u) 0 &&& reg (stage r u) 0).msb) then 0x203e3c else 0x203efe) = (0x203e3c : Word)
    rw [BitVec.and_self,regax,pos]; rfl

theorem openSelected (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (cb : OpenABI r root)
    (s : Opening r k l root sp slot v) (pc : v.pc = 0x203ce3) (ptr : v.g 4 = down sp 72)
    (saved : frameOpen r k sp ret v.ram) (bp : v.g 5 = down sp 8)
    (bx : v.g 3 = reg (stage r k) 2) (proc : v.g 14 = Roles.procAddr slot)
    (first : FirstFd (r.state k).cpu.external slot fd)
    (ax : v.g 0 = num fd.val) (ends : LiveEnds v.ram)
    (par : (memLoad v.ram (down sp 56) 32).toNat < 256)
    (tgt : memLoad v.ram (down sp 52) 32 = 0xffffffff ∨ (memLoad v.ram (down sp 52) 32).toNat < 256) :
    OpenDone r k root ret sp slot := by
  have a := s.next o i203ce3 pc trivial
  have b := a.next o i203ce6 rfl (by
    change Readable _ (v.g 5 + (-num 44)) 4; rw [bp,localDisp]
    exact (a.room room).read 52 4 (by decide) (by decide))
  let x := memLoad v.ram (down sp 52) 32
  have b := b.castReg 1 (x.setWidth 64) (by
    change (memLoad v.ram (v.g 5 + (-num 44)) 32).setWidth 64 = _
    rw [bp,localDisp])
  have c := b.next o i203ce9 rfl trivial
  have d := c.next o i203cee rfl trivial
  have e := d.next o i203cf1 rfl rfl
  have choice := indexPC x 0x203d55 0x203cf3
  by_cases missing : x = 0xffffffff
  · obtain ⟨i,h⟩ := asSlot par
    exact openCreate o room low cb e (choice.trans (ite_eq_left missing)) ptr saved bp bx proc first ax ends i h
  · obtain ⟨i,h⟩ := asSlot (tgt.resolve_left missing)
    exact openExisting o room low cb e (choice.trans (ite_eq_right missing)) ptr saved bp bx proc first ax ends h
      ((congrArg (BitVec.setWidth 64) h).trans (ix_ext i))

theorem openAfterResolve (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (cb : OpenABI r root)
    (s : Opening r k l root sp slot v) (pc : v.pc = 0x203caf) (ptr : v.g 4 = down sp 72)
    (saved : frameOpen r k sp ret v.ram) (bp : v.g 5 = down sp 8)
    (bx : v.g 3 = reg (stage r k) 2) (proc : v.g 14 = Roles.procAddr slot)
    (same : sameArea (r.state k).cpu.external v.ram 0x20d000 0x629300)
    (ends : LiveEnds (r.state k).cpu.external)
    (raw : RawResult v.ram sp 56 52 0x629400 (v.g 0)) : OpenDone r k root ret sp slot := by
  have a := s.next o i203caf pc trivial
  have b := a.next o i203cb2 rfl rfl
  have test := nonzeroPC (v.g 0) 0x203efe 0x203cb8
  by_cases ok : v.g 0 = 0
  case neg =>
    exact openReject o room low b (test.trans (ite_eq_right ok)) ptr saved _ rfl (raw.1.resolve_left ok)
  obtain ⟨par,tgt,_⟩ := raw.2 ok
  have s := b.next o i203cb8 (test.trans (ite_eq_left ok)) trivial
  have s := s.next o i203cbb rfl trivial
  have s := s.next o i203cbf rfl trivial
  have s := s.next o i203cc6 rfl trivial
  obtain ⟨s,h⟩ := s.fork o i203cca rfl rfl 0x203efe 0x203cd0 false (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact openReject o room low s pc ptr saved einval rfl (by decide)
  have s := s.next o i203cd0 pc trivial
  have s := s.next o i203cd3 rfl trivial
  obtain ⟨_,w,t,pc,mem,st,rbp,rbx,r14,_,_,out⟩ :=
    fd_alloc_slot o room s rfl proc (xorLow (v.g 6)) ptr bp
  have here := s.room room
  unfold frameOpen at saved
  have fr := saved.localStore here (d := 80) (b := 0x203cda#64) (by decide) (by simp)
  have y := s.pushSlot room i203cd5 o rfl 0x203cda 0x202120 72 (by decide) ptr id rfl
  have frame : frameOpen r k sp ret w.ram := by
    rw [mem]; exact fr.localStore (y.room room) (d := 88) (b := down sp 8) (by decide) (by simp)
  have orig : w.ram = fdStack v.ram sp := mem
  have f (i : Nat) (lim : 4 ≤ i) (bd : i ≤ 56) :
      memLoad w.ram (down sp i) 32 = memLoad v.ram (down sp i) 32 := by
    rw [orig,fdStack,stackAway room (by omega) (by decide) (by decide) lim (by omega),
      stackAway room (by omega) (by decide) (by decide) lim (by omega)]
  have live : LiveEnds w.ram := by
    rw [orig,fdStack]
    exact liveStack room (liveStack room (FsLower.ends (restrictArea same _ _ (by decide) (by decide)) ends) 80 (by decide) (by decide)) 88 (by decide) (by decide)
  have a := t.next o i203cda pc trivial
  have b := a.next o i203cdd rfl rfl
  have choice := signPC (w.g 0) 0x203efe 0x203ce3
  rcases out with ⟨bad,_⟩ | ⟨j,num,free⟩
  · exact openReject o room low b (choice.trans (by rw [bad]; decide)) st frame emfile bad (by decide)
  · have first : FirstFd (r.state k).cpu.external slot j := by
      have keep (f : Fin 32) := (same.readFd (by decide) (by decide) (by decide) slot f).1
      change FirstFd v.ram slot j at free
      unfold FirstFd at free; simp only [keep] at free; exact free
    exact openSelected o room low cb b (choice.trans (by
      rw [num,notSign _ (by have := j.isLt; omega)]; rfl)) st frame rbp (rbx.trans bx)
      (r14.trans proc) first num live (by change (memLoad w.ram (down sp 56) 32).toNat < 256; rw [f 56 (by decide) (by decide)]; exact par)
      (by change memLoad w.ram (down sp 52) 32 = 0xffffffff ∨ (memLoad w.ram (down sp 52) 32).toNat < 256; rw [f 52 (by decide) (by decide)]; exact tgt)

theorem sys_open (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x203c70 sp ret) (map : Direct.Mapped r k root)
    (slot : Fin 16) (di : reg (stage r k) 7 = Roles.procAddr slot)
    (cb : OpenABI r root) (ends : LiveEnds (r.state k).cpu.external) :
    ∃ u, OpenResult r k u root ret sp slot ∧ OpenSafe r k u slot := by
  suffices h : OpenDone r k root ret sp slot by
    obtain ⟨u,z⟩ := h
    exact ⟨u,z,sysOpen_preserves_confinedFds z⟩
  by_cases no : Deny r k
  · have d := sys_open_denied o entry.reach entry.ptr
      ⟨by rw [←down_zero sp]; exact room.cell 0 (by decide),entry.val⟩ entry.low (capabilityRead room di) no
    have h := d.result
    refine ⟨_,none,⟨h.dest,h.rsp,rfl,h.callee,h.flow.allow (by intro x hx; contradiction)⟩,?_⟩
    change (reg (stage r (k+4)) 0).msb = true
    rw [h.rax]; decide
  obtain ⟨u,s,st,sv,same,raw,bx,proc,_,bp⟩ :=
    openResolve o room entry map slot di no cb.resolve (extraOpen slot none)
  exact openAfterResolve o room entry.low cb s rfl st sv bp bx proc same ends raw

end RamfsMut
end JobChannel.HTTPS.Agent.Low
