import Kernel.Proofs.NicBarControlPath
import Kernel.Proofs.NicBarRxLoop

namespace Kernel.Proofs.Direct.NicBar.Rx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
open FlowCert
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k off : Nat} {x y : View} {m : Ram}

theorem slotControl (m : Ram) {n : Nat} (v : BitVec n) (fit : off+n/8 ≤ 16) :
    Frame ControlMem m (memStore m (slot k off) v) := by
  apply (awayWrite (k := k) (.refl m) v fit).mono
  intro p hp hit
  change 0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000 at hit
  unfold ControlMem ConfigBytes EventPage Window at hp
  omega

theorem controlFields (hk : k < 32) (pc : x.pc = 0x209153)
    (base : x.regs[15] = 0x1607000) (index : x.regs[2] = bump (k*16))
    (id : x.regs[1] = bump k) (buf : x.regs[0] = buffer k) :
    ControlPath 4 x (fun y => y = {x with pc := 0x20917a, ram := fields x.ram k}) := by
  have a := address hk base index 0xfffff000 0 (by decide)
  have b := address hk base index 0xfffff004 4 (by decide)
  have c := address hk base index 0xfffff008 8 (by decide)
  have d := address hk base index 0xfffff00c 12 (by decide)
  apply ControlPath.atPc pc
  refine ControlPath.issue (.inr ⟨ip209153,?_⟩) rfl ?_ fun _ => ?_
  · intro _ r
    change Frame ControlMem r (memStore r (effectiveSlot x 0xfffff000) 0x800#16)
    rw [a]
    exact slotControl r _ (by decide)
  · change Inside Dma (effectiveSlot x 0xfffff000) 2
    rw [a]; exact slotDma _ (by decide)
  refine ControlPath.issue (.inr ⟨ip20915e,?_⟩) rfl ?_ fun _ => ?_
  · intro _ r
    change Frame ControlMem r (memStore r (effectiveSlot x 0xfffff004) (x.regs[1].setWidth 16))
    rw [b]
    exact slotControl r _ (by decide)
  · change Inside Dma (effectiveSlot x 0xfffff004) 2
    rw [b]; exact slotDma _ (by decide)
  refine ControlPath.issue (.inr ⟨ip209167,?_⟩) rfl ?_ fun _ => ?_
  · intro _ r
    change Frame ControlMem r (memStore r (effectiveSlot x 0xfffff008) (x.regs[0].setWidth 32))
    rw [c]
    exact slotControl r _ (by decide)
  · change Inside Dma (effectiveSlot x 0xfffff008) 4
    rw [c]; exact slotDma _ (by decide)
  refine ControlPath.issue (.inr ⟨ip20916f,?_⟩) rfl ?_ fun _ => ?_
  · intro _ r
    change Frame ControlMem r (memStore r (effectiveSlot x 0xfffff00c) 0#16)
    rw [d]
    exact slotControl r _ (by decide)
  · change Inside Dma (effectiveSlot x 0xfffff00c) 2
    rw [d]; exact slotDma _ (by decide)
  apply ControlPath.done
  change View.mk 0x20917a x.regs x.flags
    (memStore (memStore (memStore (memStore x.ram (effectiveSlot x 0xfffff000) 0x800#16)
      (effectiveSlot x 0xfffff004) (x.regs[1].setWidth 16))
      (effectiveSlot x 0xfffff008) (x.regs[0].setWidth 32))
      (effectiveSlot x 0xfffff00c) 0#16) = _
  rw [a,b,c,d,id,buf,buffer,bump,bump,BitVec.setWidth_ofNat_of_le (by decide),
    BitVec.setWidth_ofNat_of_le (by decide)]
  rfl

theorem controlPhase (hk : k < 32) (pc : x.pc = 0x20918f)
    (base : x.regs[15] = 0x1607000) (index : x.regs[2] = bump (k*16))
    (flags : x.regs[7].setWidth 8 = 0x3d) (mem : x.ram = fields m k) :
    ControlPath 1 x (fun y => y = {x with pc := 0x209197,ram := NetRun.rxStored m k k}) := by
  have a := address hk base index 0xfffff003 3 (by decide)
  have phaseVal : (0x3d : BitVec 8) = BitVec.ofNat 8 (0x3c + phase k 256) := by
    rw [phase,Nat.div_eq_of_lt (by omega)] <;> decide
  apply ControlPath.atPc pc
  refine ControlPath.issue (.inr ⟨ip20918f,?_⟩) rfl ?_ fun _ => ControlPath.done ?_
  · intro _ r
    change Frame ControlMem r (memStore r (effectiveSlot x 0xfffff003) (x.regs[7].setWidth 8))
    rw [a]
    exact slotControl r _ (by decide)
  · change Inside Dma (effectiveSlot x 0xfffff003) 1
    rw [a]; exact slotDma _ (by decide)
  change View.mk 0x209197 x.regs x.flags
    (memStore x.ram (effectiveSlot x 0xfffff003) (x.regs[7].setWidth 8)) = _
  rw [mem,a,flags,phaseVal]
  rfl

theorem controlStart (pc : x.pc = 0x20913c) (count : tail x.ram 0) (back : DmaBacked x.ram) :
    ControlPath 3 x (Loop x 0) := by
  apply ControlPath.ofGuard
  apply (init pc).weaken
  rintro y ⟨ip,buf,id,base,reg,mem⟩
  refine ⟨ip,base,id,buf,mem.symm ▸ count,reg.mono ?_,mem.symm ▸ back,?_,?_⟩
  · intro i hi
    simp [scratch] at hi ⊢
    omega
  · intro pos lt
    omega
  · rw [mem]; exact .refl _

theorem controlCycle (hk : k < 32) (h : Loop x k y) : ControlPath 17 y (Loop x (k+1)) := by
  have pc : y.pc = 0x209149 := h.pc.trans (ite_eq_right (Nat.ne_of_lt hk))
  refine (ControlPath.ofGuard (index hk pc h.count)).bind (m := 15) ?_
  rintro a ⟨pa,idx,ra,ma⟩
  have base : a.regs[15] = 0x1607000 := (ra 15 (by decide) (by decide)).trans h.base
  have id : a.regs[1] = bump k := (ra 1 (by decide) (by decide)).trans h.id
  have buf : a.regs[0] = buffer k := (ra 0 (by decide) (by decide)).trans h.buf
  refine (controlFields hk pa base idx id buf).bind (m := 11) ?_
  rintro _ rfl
  have count : tail (fields a.ram k) k := tailFields (ma.symm ▸ h.count)
  refine (ControlPath.ofGuard (flags (x := {a with pc := 0x20917a,ram := fields a.ram k})
    hk rfl count)).bind (m := 7) ?_
  rintro b ⟨pb,si,fl,rb,mb⟩
  have bbase : b.regs[15] = 0x1607000 := (rb 15 (by decide) (by decide)).trans base
  have bidx : b.regs[2] = bump (k*16) := (rb 2 (by decide) (by decide)).trans idx
  have bid : b.regs[1] = bump k := (rb 1 (by decide) (by decide)).trans id
  have bbuf : b.regs[0] = buffer k := (rb 0 (by decide) (by decide)).trans buf
  refine (controlPhase (m := a.ram) hk pb bbase bidx fl mb).bind (m := 6) ?_
  rintro _ rfl
  apply ControlPath.ofGuard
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

theorem controlFill {x : View} (pc : x.pc = 0x20913c) (count : tail x.ram 0) (back : DmaBacked x.ram) :
    ControlPath 548 x (fun y => Filled x y ∧ y.regs[15] = 0x1607000) := by
  refine (controlStart pc count back).bind (m := 545) ?_
  intro y h
  refine (ControlPath.iterate (Loop x) (fun hk => controlCycle hk) 32 rfl h).bind (m := 1) ?_
  intro z hz
  apply ControlPath.ofGuard
  apply (finish (x := z) hz.pc hz.count).weaken
  rintro t ⟨last,word,reg,mem⟩
  refine ⟨?_,(reg 15 (by decide) (by decide)).trans hz.base⟩
  refine ⟨last,word,mem.symm ▸ hz.count,hz.keep.trans (reg.mono ?_),mem.symm ▸ hz.entries,?_⟩
  · intro i hi
    simp [scratch] at hi ⊢
    exact .inl hi
  · rw [mem]; exact hz.frame

end Kernel.Proofs.Direct.NicBar.Rx
