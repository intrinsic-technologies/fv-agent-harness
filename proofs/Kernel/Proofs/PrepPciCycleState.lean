import Kernel.Proofs.PrepPciCycleCert

namespace Kernel.Proofs.Direct.PrepPci.Cycle
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure AtHead (r : Cycle) (i : Nat) (x : View) : Prop where
  pc : x.pc = r.head
  count : x.regs[1] = bump i
  addr : r.addr x.regs = (barAddr (i+1)).toBitVec.setWidth 64

structure Entry (r : Cycle) (i : Nat) (x y : View) : Prop where
  pc : y.pc = if i = 5 then r.stop else r.body
  idx : r.index y.regs = bump i
  addr : r.addr y.regs = (barAddr (i+1)).toBitVec.setWidth 64
  held : r.Held x y
  ram : y.ram = x.ram

structure Compared (r : Cycle) (bars : List UInt32) (i : Nat) (x y : View) : Prop where
  held : r.Held x y
  ram : y.ram = x.ram
  idx : r.index y.regs = bump i
  out : (r.AtHead (i+1) y ∧ bars.getD (i+1) 0 = r.table.getD (i+1) 0) ∨
    (y.pc = r.stop ∧ bars.getD (i+1) 0 ≠ r.table.getD (i+1) 0)

variable {r : Cycle} {x y : View} {w : InitialWorld} {l : Loader} {i : Nat} {bars : List UInt32}

theorem begin_loop (ip : x.pc = r.start) :
    PrepCert.Cert w l 2 x (fun y => r.AtHead 0 y ∧ r.Held x y ∧ y.ram = x.ram) := by
  refine (init ip).weaken ?_
  rintro y ⟨pc,regs,mem⟩
  refine ⟨⟨pc,?_,?_⟩,⟨?_,?_,?_⟩,mem⟩
  · change y.regs[1] = 0
    simp [regs]
  · change addr r y.regs = 0x80300014
    cases r <;> simp [regs,setAddr,addr]
  · change y.regs[4] = x.regs[4]
    cases r <;> simp [regs,setAddr]
  · cases r <;> simp [regs,setAddr]
  · rintro rfl
    simp [regs,setAddr]

theorem count_five (hi : i ≤ 5) : bump i = 5 ↔ i = 5 := by
  rw [← BitVec.toNat_inj,bump,BitVec.toNat_ofNat]
  change i % 2^64 = 5 ↔ i = 5
  omega

theorem enter (state : AtHead r i x) (hi : i ≤ 5) :
    PrepCert.Cert w l 3 x (r.Entry i x) := by
  refine (guard state.pc).weaken ?_
  rintro y ⟨pc,regs,mem⟩
  have cx : (r.copyIndex x.regs)[1] = bump i := by
    cases r <;> simp [copyIndex,state.count]
  refine ⟨?_,?_,?_,⟨?_,?_,?_⟩,mem⟩
  · simpa only [cx,count_five hi] using pc
  · cases r <;> simp [regs,index,copyIndex,state.count]
  · rw [regs]
    exact Eq.trans (by cases r <;> simp [addr,copyIndex] : r.addr (r.copyIndex x.regs) = r.addr x.regs)
      state.addr
  · change y.regs[4] = x.regs[4]
    cases r <;> simp [regs,copyIndex]
  · cases r <;> simp [regs,copyIndex]
  · rintro rfl
    simp [regs,copyIndex]

theorem advanced (eq : y.regs = r.increment x.regs) (idx : r.index x.regs = bump i)
    (bx : r.addr x.regs = (barAddr (i+1)).toBitVec.setWidth 64) :
    r.Held x y ∧ r.index y.regs = bump i ∧ y.regs[0] = x.regs[0] ∧
      y.regs[1] = bump (i+1) ∧ r.addr y.regs = (barAddr (i+1+1)).toBitVec.setWidth 64 := by
  have sum : ((r.addr x.regs).setWidth 32 + 4#32).setWidth 64 =
      (barAddr (i+1+1)).toBitVec.setWidth 64 := by rw [bx,low_eax,bar_next]
  unfold increment at eq
  dsimp only at eq
  rw [sum] at eq
  have cp (v : Addr) : r.index (r.setAddr x.regs v) = bump i := by
    refine Eq.trans ?_ idx
    cases r <;> simp [index,setAddr]
  rw [cp,bump_next] at eq
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · change y.regs[4] = x.regs[4]
    cases r <;> simp [eq,setAddr]
  · cases r <;> simp [eq,setAddr]
  · rintro rfl
    simp [eq,setAddr]
  · refine Eq.trans ?_ idx
    cases r <;> simp [eq,index,setAddr]
  · cases r <;> simp [eq,setAddr]
  · simp [eq]
  · cases r <;> simp [eq,addr,setAddr]

variable [Kernel.Proofs.NetworkConfig]

theorem check (ip : x.pc = r.adv) (code : Immutable x.ram) (hi : i < 5)
    (idx : r.index x.regs = bump i) (bx : r.addr x.regs = (barAddr (i+1)).toBitVec.setWidth 64)
    (eax : x.regs[0] = (bars.getD (i+1) 0).toBitVec.setWidth 64) :
    PrepCert.Cert w l 4 x (r.Compared bars i x) := by
  refine (advance ip).bind (k := 2) ?_
  rintro z ⟨pc,regs,mem⟩
  obtain ⟨held,idx',ax,cx,bx'⟩ := advanced regs idx bx
  refine (compare pc (by rw [mem]; exact code) hi idx').weaken ?_
  rintro y ⟨dest,same,ram⟩
  simp only [ax,eax,low_eax,UInt32.toBitVec_inj] at dest
  have unchanged : r.Held z y :=
    ⟨by change y.regs[4] = z.regs[4]; rw [same],by rw [same],fun _ => by rw [same]⟩
  refine ⟨held.trans unchanged,ram.trans mem,by rw [same,idx'],?_⟩
  split at dest
  · exact .inl ⟨⟨dest,by rw [same,cx],by rw [same,bx']⟩,by assumption⟩
  · exact .inr ⟨dest,by assumption⟩

end Kernel.Proofs.Direct.PrepPci.Cycle
