import Kernel.Proofs.NicBarRxCursor
import Kernel.Proofs.NicBarRxAdvance

namespace Kernel.Proofs.Direct.NicBar.Rx
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem fromGuard {n : Nat} {x : View} {Q : View → Prop} (h : NicExec.GuardCert n x Q) :
    GuardPath n x Q := by
  induction h with
  | done result => exact .done result
  | issue site ip g safe _ ih => exact .issue (.inl ⟨site,safe⟩) ip g ih

def Preserved (p : Addr) := Away p ∧ ¬ Window 0x62a9ea 2 p
def scratch := [0,1,2,6,7,15]

structure Loop (x : View) (k : Nat) (y : View) : Prop where
  pc : y.pc = nextPc k
  base : y.regs[15] = 0x1607000
  id : y.regs[1] = bump k
  buf : y.regs[0] = buffer k
  count : tail y.ram k
  keep : KeepsRegs scratch x.regs y.regs
  backed : DmaBacked y.ram
  entries : RxEntries y.ram k
  frame : Frame Preserved x.ram y.ram

structure Filled (x y : View) : Prop where
  pc : y.pc = 0x2091b5
  word : y.regs[0] = 32
  count : tail y.ram 32
  keep : KeepsRegs scratch x.regs y.regs
  entries : RxEntries y.ram 32
  frame : Frame Preserved x.ram y.ram

variable {k : Nat} {x y : View} {m : Ram}

theorem tailFields (h : tail m k) : tail (fields m k) k := by
  have outside : Inside Away 0x62a9ea#64 2 := by
    refine ⟨by decide,by decide,?_⟩
    intro p _ hi hit
    change p.toNat < 0x62a9ec at hi
    have := hit.dma.bounds
    omega
  unfold tail
  rw [(fieldsFrame m k).load (n := 16) outside]
  exact h

theorem tailFrame (m : Ram) (n : Nat) :
    Frame (fun p => ¬ Window 0x62a9ea 2 p) m (update m n) := by
  exact Frame.afterWrite _ _ _ (.refl _) (by decide) fun _ outside lo hi => outside ⟨lo,hi⟩

theorem updateRing (m : Ram) (n : Nat) : Frame RxRing m (update m n) := by
  apply (tailFrame m n).mono
  intro p hit tail
  have := hit.dma.bounds
  unfold Window at tail
  omega

theorem maintained (h : DmaBacked m) (k : Nat) :
    DmaBacked (update (NetRun.rxStored m k k) (k+1)) := by
  intro p hp
  unfold update NetRun.rxStored
  dsimp only
  exact memStore_isSome _ _ _ _ (memStore_isSome _ _ _ _ (memStore_isSome _ _ _ _
    (memStore_isSome _ _ _ _ (memStore_isSome _ _ _ _ (memStore_isSome _ _ _ _ (h p hp))))))

theorem start (pc : x.pc = 0x20913c) (count : tail x.ram 0) (back : DmaBacked x.ram) :
    GuardPath 3 x (Loop x 0) := by
  apply fromGuard
  apply (init pc).weaken
  rintro y ⟨ip,buf,id,base,reg,mem⟩
  refine ⟨ip,base,id,buf,mem.symm ▸ count,reg.mono ?_,mem.symm ▸ back,?_,?_⟩
  · intro i hi
    simp [scratch] at hi ⊢
    omega
  · intro pos lt
    omega
  · rw [mem]; exact .refl _

theorem cycle (hk : k < 32) (h : Loop x k y) : GuardPath 17 y (Loop x (k+1)) := by
  have pc : y.pc = 0x209149 := h.pc.trans (ite_eq_right (Nat.ne_of_lt hk))
  refine (fromGuard (index hk pc h.count)).bind (m := 15) ?_
  rintro a ⟨pa,idx,ra,ma⟩
  have base : a.regs[15] = 0x1607000 := (ra 15 (by decide) (by decide)).trans h.base
  have id : a.regs[1] = bump k := (ra 1 (by decide) (by decide)).trans h.id
  have buf : a.regs[0] = buffer k := (ra 0 (by decide) (by decide)).trans h.buf
  refine (writeFields hk pa base idx id buf).bind (m := 11) ?_
  rintro _ rfl
  have count : tail (fields a.ram k) k := tailFields (ma.symm ▸ h.count)
  refine (fromGuard (flags (x := {a with pc := 0x20917a,ram := fields a.ram k})
    hk rfl count)).bind (m := 7) ?_
  rintro b ⟨pb,si,fl,rb,mb⟩
  have bbase : b.regs[15] = 0x1607000 := (rb 15 (by decide) (by decide)).trans base
  have bidx : b.regs[2] = bump (k*16) := (rb 2 (by decide) (by decide)).trans idx
  have bid : b.regs[1] = bump k := (rb 1 (by decide) (by decide)).trans id
  have bbuf : b.regs[0] = buffer k := (rb 0 (by decide) (by decide)).trans buf
  refine (writePhase (m := a.ram) hk pb bbase bidx fl mb).bind (m := 6) ?_
  rintro _ rfl
  apply fromGuard
  apply (Rx.advance (x := {b with pc := 0x209197,ram := NetRun.rxStored a.ram k k})
    hk rfl si bid bbuf).weaken
  rintro c ⟨pc',buf',id',rc,mc⟩
  change c.ram = update (NetRun.rxStored a.ram k k) (k+1) at mc
  rw [ma] at mc
  refine ⟨pc',(rc 15 (by decide) (by decide)).trans bbase,id',buf',?_,h.keep.trans ?_,?_,?_,?_⟩
  · rw [mc]
    exact read_back _ _ _ (by decide) (by decide)
  · intro j hj keep
    simp [scratch] at keep
    exact (rc j hj (by simp; omega)).trans ((rb j hj (by simp; omega)).trans
      (ra j hj (by simp; omega)))
  · rw [mc]; exact maintained h.backed k
  · rw [mc]
    exact (h.entries.extend hk h.backed).frame (updateRing _ _)
  · rw [mc]
    exact (h.frame.trans ((storedFrame y.ram k).mono fun _ hp => hp.1)).trans
      ((tailFrame _ _).mono fun _ hp => hp.2)

theorem fill (pc : x.pc = 0x20913c) (count : tail x.ram 0) (back : DmaBacked x.ram) :
    GuardPath 548 x (Filled x) := by
  refine (start pc count back).bind (m := 545) ?_
  intro y h
  refine (GuardPath.iterate (Loop x) (fun hk => cycle hk) 32 rfl h).bind (m := 1) ?_
  intro z hz
  apply fromGuard
  apply (finish (x := z) hz.pc hz.count).weaken
  rintro t ⟨last,word,reg,mem⟩
  refine ⟨last,word,mem.symm ▸ hz.count,hz.keep.trans (reg.mono ?_),mem.symm ▸ hz.entries,?_⟩
  · intro i hi
    simp [scratch] at hi ⊢
    exact .inl hi
  · rw [mem]; exact hz.frame

end Kernel.Proofs.Direct.NicBar.Rx
