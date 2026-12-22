import Kernel.Proofs.SysTransitionTokenBody

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Token
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.PageTable
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {x y z u : View} {p : Addr}

noncomputable def access (x : View) : Addr :=
  Direct.UserCopy.Access.result x.ram true 0 x.regs[6] (size x.ram)

noncomputable def answer (x : View) : Addr := if access x = 0 then size x.ram else access x

def OffStack (p : Addr) : Prop := ¬ Window 0x123feb0 104 p
def Preserved (p : Addr) : Prop := OffStack p ∧ ¬ (c6iMetalLayout.slotRange 0).contains p

structure Complete (x u : View) : Prop where
  pc : u.pc = 0x200cae
  sp : u.regs[4] = 0x123ff20
  value : u.regs[0] = answer x
  bp : u.regs[5] = x.regs[5]
  bx : u.regs[3] = x.regs[3]
  r12 : u.regs[12] = x.regs[12]
  r13 : u.regs[13] = x.regs[13]
  r14 : u.regs[14] = x.regs[14]
  r15 : u.regs[15] = x.regs[15]
  frame : Frame Preserved x.ram u.ram
  fault : access x ≠ 0 → u.regs[0] = 0xfffffffffffffff2 ∧ Frame OffStack x.ram u.ram
  bytes : access x = 0 → ∀ j, j < (size x.ram).toNat →
    ∃ p, userByteAddress x.ram 0 (x.regs[6].toNat+j) true p ∧
      peek u.ram p = peek x.ram (0x100000000 + bump j)

theorem OffStack.outside (h : OffStack p) : Outside p := by
  unfold OffStack Window at h
  unfold Outside Window
  omega

theorem OffStack.noScratch (h : OffStack p) : ¬ Direct.UserCopy.Bulk.scratch 0x123fec0 p := by
  unfold OffStack Window at h
  change ¬ Window 0x123feb0 88 p
  unfold Window
  omega

theorem bodyWord {a : Addr} (r : BodyResult x y z)
    (off : a.toNat+8 ≤ 0x123feb0 ∨ 0x123ff08 ≤ a.toNat) (lo : 0x100000 ≤ a.toNat)
    (hi : a.toNat+8 ≤ 2^30) : memLoad z.ram a 64 = memLoad y.ram a 64 := by
  apply r.frame.load
  refine ⟨hi,lo,?_⟩
  intro p lower upper
  change p.toNat < a.toNat+8 at upper
  refine ⟨?_,?_⟩
  · change ¬ Window 0x123feb0 88 p
    unfold Window
    omega
  · intro hit
    have := Direct.UserCopy.Bulk.slot_high (i := 0) (a := p) hit
    omega

theorem bodyFrame (c : Copy x y) (r : BodyResult x y z) : Frame Preserved x.ram z.ram :=
  (c.frame.mono fun _ h => h.1.outside).trans
    (r.frame.mono fun _ h => ⟨h.1.noScratch,h.2⟩)

theorem bodyAccess (c : Copy x y) (r : BodyResult x y z) : z.regs[0] = access x :=
  r.result.trans (Direct.UserCopy.Access.result_frame c.pages true x.regs[6] (size x.ram))

theorem after (entry : Entry x) (c : Copy x y) (r : BodyResult x y z) : AfterCopy z :=
  ⟨r.pc,r.sp,(bodyWord r (by decide) (by decide) (by decide)).trans (c.words entry).2.2⟩

theorem bodySize (c : Copy x y) (r : BodyResult x y z) : size z.ram = size x.ram := by
  unfold size
  rw [bodyWord (a := 0x226bb8) r (by decide) (by decide) (by decide),c.mem,savedStack]
  simp (disch := decide +kernel) [read_past]

theorem returned (entry : Entry x) (src : Source x.ram) (c : Copy x y) (r : BodyResult x y z)
    (ret : Returned z (answer x) u) : Complete x u := by
  refine ⟨ret.pc,ret.sp,ret.value,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ret.bp,bodyWord (a := 0x123ff10) r (by decide) (by decide) (by decide),(c.words entry).2.1]
  · rw [ret.keep 3 (by decide) (by decide),r.bx,c.keep 3 (by decide) (by decide)]
  · rw [ret.keep 12 (by decide) (by decide),r.r12,c.keep 12 (by decide) (by decide)]
  · rw [ret.keep 13 (by decide) (by decide),r.r13,c.keep 13 (by decide) (by decide)]
  · rw [ret.keep 14 (by decide) (by decide),r.r14,c.keep 14 (by decide) (by decide)]
  · rw [ret.keep 15 (by decide) (by decide),r.r15,c.keep 15 (by decide) (by decide)]
  · rw [ret.mem]
    exact bodyFrame c r
  · intro bad
    have ne : z.regs[0] ≠ 0 := fun eq => bad ((bodyAccess c r).symm.trans eq)
    rw [ret.value,answer,ite_eq_right bad,ret.mem]
    refine ⟨(bodyAccess c r).symm.trans (r.classify.resolve_left ne),?_⟩
    exact (c.frame.mono fun _ h => h.outside).trans
      ((r.unchanged (.inr ne)).mono fun _ h => h.noScratch)
  · intro ok j lt
    obtain ⟨p,addr,byte⟩ := r.bytes ((bodyAccess c r).trans ok) j lt
    rw [ret.mem]
    exact ⟨p,c.address src addr,byte.trans (c.payload src lt)⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.Token
