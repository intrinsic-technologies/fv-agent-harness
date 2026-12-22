import Kernel.Proofs.FlowCertZero
import Kernel.Proofs.FlowCertSites

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def page (k : Nat) : Addr := bump (0x1600000 + 4096*k)
def pagePc (k : Nat) : Addr := if k = 32 then 0x208de8 else 0x208dd0
def preserved (p : Addr) := ¬ Window 0x1601000 (4096*32) p ∧ ¬ Window 0x123fe80 16 p
def initialized (k : Nat) (m : Ram) :=
  ∀ p, Window 0x1601000 (4096*k) p → peek m p = some 0

structure PageLoop (x : View) (k : Nat) (y : View) : Prop where
  pc : y.pc = pagePc k
  bx : y.regs[3] = page k
  sp : y.regs[4] = 0x123fe90
  regs : KeepsRegs [0,1,3,7] x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  clear : initialized k y.ram
  frame : Frame preserved x.ram y.ram

variable {x y z t : View} {k : Nat}

theorem pageAdd (k : Nat) : page k + 4096#64 = page (k+1) := by
  change bump _ + bump 4096 = _
  rw [bump_add,page,Nat.mul_succ,Nat.add_assoc]

theorem pageNat (hk : k < 32) :
    (page (k+1)).toNat = 0x1601000 + 4096*k := by
  unfold page bump
  rw [addr_nat (by omega)]
  omega

theorem pageInside (hk : k < 32) : Inside Dma (page (k+1)) 4096 := by
  have := pageNat hk
  refine ⟨by omega,by omega,?_⟩
  intro p lo hi
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  omega

theorem pageBranch (hk : k < 32) :
    (if condHolds 2 (cmpSpec (page (k+1)) 0x1620000#64)
     then 0x208dd0#64 else 0x208de8#64) = pagePc (k+1) := by
  change (if decide ((page (k+1)).toNat < 0x1620000) then _ else _) = _
  simp only [pageNat hk,decide_eq_true_eq,pagePc]
  split <;> split <;> first | rfl | omega

theorem pagesStartGuard (pc : x.pc = 0x208dcb) (sp : x.regs[4] = 0x123fe90) :
    NicExec.GuardCert 1 x (PageLoop x 0) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_208dcb []
  apply NicExec.GuardCert.done
  refine ⟨rfl,?_,?_,?_,⟨StatusFlags.ofRFLAGS x.flags,(StatusFlags.store_ofRFLAGS _).symm⟩,
    ?_,Frame.refl _⟩
  · simp [page,bump]
  · simp [sp]
  · intro j hj free
    have ne : 3 ≠ j := fun e => free (by simp [e])
    simp [ne]
  · intro p hp
    unfold Window at hp
    omega

structure Called (y : View) (k : Nat) (z : View) : Prop where
  pc : z.pc = 0x206f40
  bx : z.regs[3] = page (k+1)
  arg : z.regs[7] = page (k+1)
  sp : z.regs[4] = 0x123fe88
  regs : KeepsRegs [3,4,7] y.regs z.regs
  flags : ∃ f : StatusFlags, z.flags = f.store y.flags
  ram : z.ram = memStore y.ram 0x123fe88 0x208ddf#64

theorem pageCallGuard (hk : k < 32) (h : PageLoop x k y) : NicExec.GuardCert 3 y (Called y k) := by
  have pc : y.pc = 0x208dd0 := h.pc.trans (by simp [pagePc,Nat.ne_of_lt hk])
  apply NicExec.GuardCert.atPc pc
  guard_flow_208dd0 [h.sp,h.bx,pageAdd]
  apply NicExec.GuardCert.done
  simp only [h.sp]
  refine ⟨rfl,?_,?_,?_,?_,⟨_,rfl⟩,rfl⟩
  · simp
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨n3,n4,n7⟩ := free
    simp [Ne.symm n3,Ne.symm n4,Ne.symm n7]

theorem clearedByte {a p : Addr} {m : Ram} (h : ZeroPage.initialized a 512 m)
    (hp : Window a.toNat 4096 p) : peek m p = some 0 := by
  unfold Window at hp
  let i := p.toNat - a.toNat
  have lt : i < 4096 := by unfold i; omega
  have byte := h (i/8) (by omega) (i%8) (by omega)
  have addr : ZeroPage.offset a (i/8) + BitVec.ofNat 64 (i%8) = p := by
    unfold ZeroPage.offset
    rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.div_add_mod]
    apply BitVec.eq_of_toNat_eq
    rw [addr_sum _ _ (by unfold i; omega)]
    unfold i; omega
  rw [addr] at byte
  simpa [octet] using byte

theorem pageMemory (hk : k < 32) (h : PageLoop x k y) (c : Called y k z)
    (ret : ZeroPage.Post 0x123fe80 0x208ddf (page (k+1)) z t) :
    initialized (k+1) t.ram ∧ Frame preserved x.ram t.ram := by
  have addr := pageNat hk
  have frame : Frame (fun p => ZeroPage.away (page (k+1)) p ∧ ¬ Window 0x123fe80 16 p)
      y.ram t.ram := by
    refine Frame.trans ?_ (ret.frame.mono ?_)
    · rw [c.ram]
      exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun p hp lo hi => by
        apply hp.2
        simp only [BitVec.reduceToNat] at lo hi
        unfold Window; omega
    · intro p hp
      refine ⟨hp.1,?_⟩
      change ¬ Window 0x123fe80 8 p
      apply mt _ hp.2
      unfold Window; omega
  constructor
  · intro p hp
    by_cases inPage : Window (page (k+1)).toNat 4096 p
    · exact clearedByte ret.cleared inPage
    unfold Window at hp inPage
    rw [frame _ ⟨inPage,by unfold Window; omega⟩]
    exact h.clear p (by unfold Window; omega)
  · apply h.frame.trans
    apply frame.mono
    intro p hp
    refine ⟨?_,hp.2⟩
    have := hp.1
    unfold ZeroPage.away Window
    unfold Window at this
    omega

theorem pageReturnGuard (hk : k < 32) (h : PageLoop x k y) (c : Called y k z)
    (ret : ZeroPage.Post 0x123fe80 0x208ddf (page (k+1)) z t) :
    NicExec.GuardCert 2 t (PageLoop x (k+1)) := by
  have bx : t.regs[3] = page (k+1) := (ret.regs 3 (by decide) (by decide)).trans c.bx
  have st : t.regs[4] = 0x123fe90 := ret.sp
  obtain ⟨cleared,frame⟩ := pageMemory hk h c ret
  apply NicExec.GuardCert.atPc ret.pc
  guard_flow_208ddf [bx]
  apply NicExec.GuardCert.done
  refine ⟨pageBranch hk,bx,st,?_,?_,cleared,frame⟩
  · intro j hj free
    by_cases stack : j = 4
    · subst j
      exact (st.trans h.sp.symm).trans (h.regs _ hj free)
    have ne := free
    simp at ne
    exact (ret.regs j hj (by simp; omega)).trans
      ((c.regs j hj (by simp; omega)).trans (h.regs j hj free))
  · obtain ⟨_,hf⟩ := h.flags
    obtain ⟨_,cf⟩ := c.flags
    rw [ret.flags,cf,hf,Form.overwrite,Form.overwrite,Form.overwrite]
    exact ⟨_,rfl⟩

theorem pageStepPath (hk : k < 32) (h : PageLoop x k y) :
    GuardPath 2065 y (PageLoop x (k+1)) := by
  refine (GuardPath.ofGuard (pageCallGuard hk h)).bind (m := 2062) ?_
  intro z c
  have fetch : memLoad z.ram 0x123fe88 64 = 0x208ddf := by rw [c.ram,word64_at]; rfl
  exact (dmaZeroPagePath c.pc c.arg (pageInside hk) c.sp fetch).bind (m := 2) fun _ ret =>
    .ofGuard (pageReturnGuard hk h c ret)

theorem nicPagesPath (pc : x.pc = 0x208dcb) (sp : x.regs[4] = 0x123fe90) :
    GuardPath (1+2065*32) x (PageLoop x 32) :=
  (GuardPath.ofGuard (pagesStartGuard pc sp)).bind fun _ h =>
    GuardPath.iterate (PageLoop x) (fun lt => pageStepPath lt) 32 rfl h

end Kernel.Proofs.Direct.FlowCert
